-- Supabase SQL Editor-də BİR DƏFƏ işlədin. Bu, çox böyük tək hasta yazılarının
-- (30+ MB rentgen/foto) server-tərəfli "57014 statement timeout" xətası ilə
-- kəsilməsinin qarşısını alır (authenticated rolu üçün defolt limit çox aşağıdır).
alter role authenticated set statement_timeout = '120s';

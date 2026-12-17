(* The Zelus compiler, version 2.2-dev
  (2026-12-15-15:53) *)
open Ztypes
let brake = (-4.)

let k_brake = 0.125

let initial_distance = 60.

let initial_speed = 20.

let max_speed = 35.

let margin = 1.

let security_distance = 50.

let lead_speed = 5.

type ('k , 'j , 'i , 'h , 'g , 'f , 'e , 'd , 'c , 'b , 'a) _exec =
  { mutable major_113 : 'k ;
    mutable h_133 : 'j ;
    mutable h_131 : 'i ;
    mutable i_129 : 'h ;
    mutable next_128 : 'g ;
    mutable next_127 : 'f ;
    mutable next_126 : 'e ;
    mutable derivative_tuple_117 : 'd ;
    mutable derivative_tuple_116 : 'c ;
    mutable derivative_tuple_115 : 'b ; mutable derivative_tuple_114 : 'a }

let exec (cstate_222:Ztypes.cstate) = 
  
  let exec_alloc _ =
    cstate_222.cmax <- (+) cstate_222.cmax  4 ;
    cstate_222.zmax <- (+) cstate_222.zmax  3;
    { major_113 = false ;
      h_133 = 42. ;
      h_131 = (42.:float) ;
      i_129 = (false:bool) ;
      next_128 = { zin = false; zout = 1. } ;
      next_127 = { zin = false; zout = 1. } ;
      next_126 = { zin = false; zout = 1. } ;
      derivative_tuple_117 = { pos = 42.; der = 0. } ;
      derivative_tuple_116 = { pos = 42.; der = 0. } ;
      derivative_tuple_115 = { pos = 42.; der = 0. } ;
      derivative_tuple_114 = { pos = 42.; der = 0. } } in
  let exec_step self ((time_112:float) , ()) =
    ((let (cindex_223:int) = cstate_222.cindex in
      let cpos_225 = ref (cindex_223:int) in
      let (zindex_224:int) = cstate_222.zindex in
      let zpos_226 = ref (zindex_224:int) in
      cstate_222.cindex <- (+) cstate_222.cindex  4 ;
      cstate_222.zindex <- (+) cstate_222.zindex  3 ;
      self.major_113 <- cstate_222.major ;
      (if cstate_222.major then
       for i_1 = cindex_223 to 3 do Zls.set cstate_222.dvec  i_1  0. done
       else ((self.derivative_tuple_117.pos <- Zls.get cstate_222.cvec 
                                                       !cpos_225 ;
              cpos_225 := (+) !cpos_225  1) ;
             (self.derivative_tuple_116.pos <- Zls.get cstate_222.cvec 
                                                       !cpos_225 ;
              cpos_225 := (+) !cpos_225  1) ;
             (self.derivative_tuple_115.pos <- Zls.get cstate_222.cvec 
                                                       !cpos_225 ;
              cpos_225 := (+) !cpos_225  1) ;
             (self.derivative_tuple_114.pos <- Zls.get cstate_222.cvec 
                                                       !cpos_225 ;
              cpos_225 := (+) !cpos_225  1))) ;
      (let (result_227:(float  * float  * float  * float)) =
           let h_132 = ref (infinity:float) in
           let encore_130 = ref (false:bool) in
           let (l_122:float) = self.derivative_tuple_114.pos in
           let (l_123:float) = self.derivative_tuple_115.pos in
           let (l_124:float) = self.derivative_tuple_116.pos in
           let (l_125:float) = self.derivative_tuple_117.pos in
           (begin match (self.next_126.zin ,
                         self.next_127.zin , self.next_128.zin) with
                  | (_ , _ , true) ->
                      let (derivative_tuple_136:float) = l_122 in
                      let (derivative_tuple_137:float) = l_123 in
                      let (derivative_tuple_134:float) = l_124 in
                      let ((copy_198:float) ,
                           (copy_199:float) ,
                           (copy_200:float) , (copy_201:float)) =
                          ((derivative_tuple_136 ,
                            derivative_tuple_137 ,
                            derivative_tuple_134 , (-4.)) : (float  *
                                                             float  *
                                                             float  * float)) in
                      self.derivative_tuple_117.pos <- copy_201 ;
                      self.derivative_tuple_116.pos <- copy_200 ;
                      self.derivative_tuple_115.pos <- copy_199 ;
                      self.derivative_tuple_114.pos <- copy_198 ;
                      encore_130 := true ;
                      (let (derivative_tuple_135:float) = l_125 in
                       ())
                  | (_ , true , _) ->
                      let (derivative_tuple_140:float) = l_122 in
                      let (derivative_tuple_141:float) = l_123 in
                      let (derivative_tuple_138:float) = l_124 in
                      let ((copy_202:float) ,
                           (copy_203:float) ,
                           (copy_204:float) , (copy_205:float)) =
                          ((derivative_tuple_140 ,
                            derivative_tuple_141 , derivative_tuple_138 , 0.) : 
                          (float  * float  * float  * float)) in
                      self.derivative_tuple_117.pos <- copy_205 ;
                      self.derivative_tuple_116.pos <- copy_204 ;
                      self.derivative_tuple_115.pos <- copy_203 ;
                      self.derivative_tuple_114.pos <- copy_202 ;
                      encore_130 := true ;
                      (let (derivative_tuple_139:float) = l_125 in
                       ())
                  | (true , _ , _) ->
                      let (derivative_tuple_144:float) = l_122 in
                      let (derivative_tuple_145:float) = l_123 in
                      let (derivative_tuple_142:float) = l_124 in
                      let ((copy_206:float) ,
                           (copy_207:float) ,
                           (copy_208:float) , (copy_209:float)) =
                          ((derivative_tuple_144 ,
                            derivative_tuple_145 , derivative_tuple_142 , 0.) : 
                          (float  * float  * float  * float)) in
                      self.derivative_tuple_117.pos <- copy_209 ;
                      self.derivative_tuple_116.pos <- copy_208 ;
                      self.derivative_tuple_115.pos <- copy_207 ;
                      self.derivative_tuple_114.pos <- copy_206 ;
                      encore_130 := true ;
                      (let (derivative_tuple_143:float) = l_125 in
                       ())
                  | _ -> ()  end) ;
           self.h_131 <- (if !encore_130 then 0. else infinity) ;
           h_132 := min !h_132  self.h_131 ;
           self.h_133 <- !h_132 ;
           (begin match self.i_129 with
                  | true ->
                      let ((derivative_147:float) ,
                           (derivative_148:float) ,
                           (derivative_149:float) , (derivative_150:float)) =
                          ((initial_distance , initial_speed , 2. , 0.) : 
                          (float  * float  * float  * float)) in
                      self.derivative_tuple_114.pos <- derivative_147 ;
                      self.derivative_tuple_115.pos <- derivative_148 ;
                      self.derivative_tuple_116.pos <- derivative_149 ;
                      self.derivative_tuple_117.pos <- derivative_150
                  | false -> ()  end) ;
           self.i_129 <- false ;
           (let (distance_120:float) = self.derivative_tuple_114.pos in
            let (speed_121:float) = self.derivative_tuple_115.pos in
            self.next_128.zout <- (+.) ((+.) ((~-.) distance_120) 
                                             (( *. ) (( *. ) k_brake 
                                                             ((-.) speed_121 
                                                                   lead_speed))
                                                     
                                                     ((-.) speed_121 
                                                           lead_speed))) 
                                       security_distance ;
            (let (acceleration_118:float) = self.derivative_tuple_116.pos in
             self.next_127.zout <- (+.) ((~-.) acceleration_118)  brake ;
             self.next_126.zout <- (+.) ((~-.) speed_121)  lead_speed ;
             self.derivative_tuple_114.der <- (-.) lead_speed  speed_121 ;
             self.derivative_tuple_115.der <- acceleration_118 ;
             (let (dacc_119:float) = self.derivative_tuple_117.pos in
              self.derivative_tuple_116.der <- dacc_119 ;
              self.derivative_tuple_117.der <- 0. ;
              (distance_120 , speed_121 , acceleration_118 , acceleration_118)))) in
       cstate_222.horizon <- min cstate_222.horizon  self.h_133 ;
       cpos_225 := cindex_223 ;
       (if cstate_222.major then
        (((Zls.set cstate_222.cvec  !cpos_225  self.derivative_tuple_117.pos
           ; cpos_225 := (+) !cpos_225  1) ;
          (Zls.set cstate_222.cvec  !cpos_225  self.derivative_tuple_116.pos
           ; cpos_225 := (+) !cpos_225  1) ;
          (Zls.set cstate_222.cvec  !cpos_225  self.derivative_tuple_115.pos
           ; cpos_225 := (+) !cpos_225  1) ;
          (Zls.set cstate_222.cvec  !cpos_225  self.derivative_tuple_114.pos
           ; cpos_225 := (+) !cpos_225  1)) ;
         ((self.next_128.zin <- false) ;
          (self.next_127.zin <- false) ; (self.next_126.zin <- false)))
        else (((self.next_128.zin <- Zls.get_zin cstate_222.zinvec  !zpos_226
                ; zpos_226 := (+) !zpos_226  1) ;
               (self.next_127.zin <- Zls.get_zin cstate_222.zinvec  !zpos_226
                ; zpos_226 := (+) !zpos_226  1) ;
               (self.next_126.zin <- Zls.get_zin cstate_222.zinvec  !zpos_226
                ; zpos_226 := (+) !zpos_226  1)) ;
              zpos_226 := zindex_224 ;
              ((Zls.set cstate_222.zoutvec  !zpos_226  self.next_128.zout ;
                zpos_226 := (+) !zpos_226  1) ;
               (Zls.set cstate_222.zoutvec  !zpos_226  self.next_127.zout ;
                zpos_226 := (+) !zpos_226  1) ;
               (Zls.set cstate_222.zoutvec  !zpos_226  self.next_126.zout ;
                zpos_226 := (+) !zpos_226  1)) ;
              ((Zls.set cstate_222.dvec 
                        !cpos_225  self.derivative_tuple_117.der ;
                cpos_225 := (+) !cpos_225  1) ;
               (Zls.set cstate_222.dvec 
                        !cpos_225  self.derivative_tuple_116.der ;
                cpos_225 := (+) !cpos_225  1) ;
               (Zls.set cstate_222.dvec 
                        !cpos_225  self.derivative_tuple_115.der ;
                cpos_225 := (+) !cpos_225  1) ;
               (Zls.set cstate_222.dvec 
                        !cpos_225  self.derivative_tuple_114.der ;
                cpos_225 := (+) !cpos_225  1)))) ; result_227)):float *
                                                                float *
                                                                float * float) in
   let exec_reset self  =
     (self.i_129 <- true:unit) in
  Node { alloc = exec_alloc; step = exec_step ; reset = exec_reset }
type ('m , 'l , 'k , 'j , 'i , 'h , 'g , 'f , 'e , 'd , 'c , 'b , 'a) _main =
  { mutable major_152 : 'm ;
    mutable h_180 : 'l ;
    mutable h_178 : 'k ;
    mutable i_176 : 'j ;
    mutable next_175 : 'i ;
    mutable next_174 : 'h ;
    mutable next_173 : 'g ;
    mutable h_171 : 'f ;
    mutable result_166 : 'e ;
    mutable derivative_tuple_161 : 'd ;
    mutable derivative_tuple_160 : 'c ;
    mutable derivative_tuple_159 : 'b ; mutable derivative_tuple_158 : 'a }

let main (cstate_228:Ztypes.cstate) = 
  
  let main_alloc _ =
    cstate_228.cmax <- (+) cstate_228.cmax  4 ;
    cstate_228.zmax <- (+) cstate_228.zmax  3;
    { major_152 = false ;
      h_180 = 42. ;
      h_178 = (42.:float) ;
      i_176 = (false:bool) ;
      next_175 = { zin = false; zout = 1. } ;
      next_174 = { zin = false; zout = 1. } ;
      next_173 = { zin = false; zout = 1. } ;
      h_171 = (42.:float) ;
      result_166 = (():unit) ;
      derivative_tuple_161 = { pos = 42.; der = 0. } ;
      derivative_tuple_160 = { pos = 42.; der = 0. } ;
      derivative_tuple_159 = { pos = 42.; der = 0. } ;
      derivative_tuple_158 = { pos = 42.; der = 0. } } in
  let main_step self ((time_151:float) , ()) =
    ((let (cindex_229:int) = cstate_228.cindex in
      let cpos_231 = ref (cindex_229:int) in
      let (zindex_230:int) = cstate_228.zindex in
      let zpos_232 = ref (zindex_230:int) in
      cstate_228.cindex <- (+) cstate_228.cindex  4 ;
      cstate_228.zindex <- (+) cstate_228.zindex  3 ;
      self.major_152 <- cstate_228.major ;
      (if cstate_228.major then
       for i_1 = cindex_229 to 3 do Zls.set cstate_228.dvec  i_1  0. done
       else ((self.derivative_tuple_161.pos <- Zls.get cstate_228.cvec 
                                                       !cpos_231 ;
              cpos_231 := (+) !cpos_231  1) ;
             (self.derivative_tuple_160.pos <- Zls.get cstate_228.cvec 
                                                       !cpos_231 ;
              cpos_231 := (+) !cpos_231  1) ;
             (self.derivative_tuple_159.pos <- Zls.get cstate_228.cvec 
                                                       !cpos_231 ;
              cpos_231 := (+) !cpos_231  1) ;
             (self.derivative_tuple_158.pos <- Zls.get cstate_228.cvec 
                                                       !cpos_231 ;
              cpos_231 := (+) !cpos_231  1))) ;
      (let (result_233:unit) =
           let h_179 = ref (infinity:float) in
           let encore_177 = ref (false:bool) in
           let (l_167:float) = self.derivative_tuple_158.pos in
           let (l_168:float) = self.derivative_tuple_159.pos in
           let (l_169:float) = self.derivative_tuple_160.pos in
           let (l_170:float) = self.derivative_tuple_161.pos in
           (begin match (self.next_173.zin ,
                         self.next_174.zin , self.next_175.zin) with
                  | (_ , _ , true) ->
                      let (derivative_tuple_183:float) = l_167 in
                      let (derivative_tuple_184:float) = l_168 in
                      let (derivative_tuple_181:float) = l_169 in
                      let ((copy_210:float) ,
                           (copy_211:float) ,
                           (copy_212:float) , (copy_213:float)) =
                          ((derivative_tuple_183 ,
                            derivative_tuple_184 ,
                            derivative_tuple_181 , (-4.)) : (float  *
                                                             float  *
                                                             float  * float)) in
                      self.derivative_tuple_161.pos <- copy_213 ;
                      self.derivative_tuple_160.pos <- copy_212 ;
                      self.derivative_tuple_159.pos <- copy_211 ;
                      self.derivative_tuple_158.pos <- copy_210 ;
                      encore_177 := true ;
                      (let (derivative_tuple_182:float) = l_170 in
                       ())
                  | (_ , true , _) ->
                      let (derivative_tuple_187:float) = l_167 in
                      let (derivative_tuple_188:float) = l_168 in
                      let (derivative_tuple_185:float) = l_169 in
                      let ((copy_214:float) ,
                           (copy_215:float) ,
                           (copy_216:float) , (copy_217:float)) =
                          ((derivative_tuple_187 ,
                            derivative_tuple_188 , derivative_tuple_185 , 0.) : 
                          (float  * float  * float  * float)) in
                      self.derivative_tuple_161.pos <- copy_217 ;
                      self.derivative_tuple_160.pos <- copy_216 ;
                      self.derivative_tuple_159.pos <- copy_215 ;
                      self.derivative_tuple_158.pos <- copy_214 ;
                      encore_177 := true ;
                      (let (derivative_tuple_186:float) = l_170 in
                       ())
                  | (true , _ , _) ->
                      let (derivative_tuple_191:float) = l_167 in
                      let (derivative_tuple_192:float) = l_168 in
                      let (derivative_tuple_189:float) = l_169 in
                      let ((copy_218:float) ,
                           (copy_219:float) ,
                           (copy_220:float) , (copy_221:float)) =
                          ((derivative_tuple_191 ,
                            derivative_tuple_192 , derivative_tuple_189 , 0.) : 
                          (float  * float  * float  * float)) in
                      self.derivative_tuple_161.pos <- copy_221 ;
                      self.derivative_tuple_160.pos <- copy_220 ;
                      self.derivative_tuple_159.pos <- copy_219 ;
                      self.derivative_tuple_158.pos <- copy_218 ;
                      encore_177 := true ;
                      (let (derivative_tuple_190:float) = l_170 in
                       ())
                  | _ -> ()  end) ;
           self.h_178 <- (if !encore_177 then 0. else infinity) ;
           (if self.i_176 then self.h_171 <- (+.) time_151  0.) ;
           (let (z_172:bool) =
                (&&) self.major_152  ((>=) time_151  self.h_171) in
            self.h_171 <- (if z_172 then (+.) self.h_171  0.1 else self.h_171)
            ;
            h_179 := min !h_179  (min self.h_178  self.h_171) ;
            self.h_180 <- !h_179 ;
            (begin match self.i_176 with
                   | true ->
                       let ((derivative_194:float) ,
                            (derivative_195:float) ,
                            (derivative_196:float) , (derivative_197:float)) =
                           ((initial_distance , initial_speed , 2. , 0.) : 
                           (float  * float  * float  * float)) in
                       self.derivative_tuple_158.pos <- derivative_194 ;
                       self.derivative_tuple_159.pos <- derivative_195 ;
                       self.derivative_tuple_160.pos <- derivative_196 ;
                       self.derivative_tuple_161.pos <- derivative_197
                   | false -> ()  end) ;
            self.i_176 <- false ;
            (let () = () in
             let (distance_164:float) = self.derivative_tuple_158.pos in
             let (speed_165:float) = self.derivative_tuple_159.pos in
             self.next_175.zout <- (+.) ((+.) ((~-.) distance_164) 
                                              (( *. ) (( *. ) k_brake 
                                                              ((-.) speed_165
                                                                    
                                                                    lead_speed))
                                                      
                                                      ((-.) speed_165 
                                                            lead_speed))) 
                                        security_distance ;
             (let (acceleration_162:float) = self.derivative_tuple_160.pos in
              self.next_174.zout <- (+.) ((~-.) acceleration_162)  brake ;
              self.next_173.zout <- (+.) ((~-.) speed_165)  lead_speed ;
              self.derivative_tuple_158.der <- (-.) lead_speed  speed_165 ;
              self.derivative_tuple_159.der <- acceleration_162 ;
              (let (dacc_163:float) = self.derivative_tuple_161.pos in
               self.derivative_tuple_160.der <- dacc_163 ;
               self.derivative_tuple_161.der <- 0. ;
               (let (distance_154:float) = distance_164 in
                let (speed_156:float) = speed_165 in
                let (acceleration_153:float) = acceleration_162 in
                let (lead_speed_155:float) = acceleration_162 in
                let (trigger_157:zero) = z_172 in
                (begin match trigger_157 with
                       | true ->
                           let _ = print_float distance_154 in
                           let _ = print_string "," in
                           let _ = print_float speed_156 in
                           let _ = print_string "," in
                           let _ = print_float acceleration_153 in
                           let _ = print_string "," in
                           let _ = print_float lead_speed_155 in
                           self.result_166 <- print_newline ()
                       | _ -> self.result_166 <- ()  end) ; self.result_166))))) in
       cstate_228.horizon <- min cstate_228.horizon  self.h_180 ;
       cpos_231 := cindex_229 ;
       (if cstate_228.major then
        (((Zls.set cstate_228.cvec  !cpos_231  self.derivative_tuple_161.pos
           ; cpos_231 := (+) !cpos_231  1) ;
          (Zls.set cstate_228.cvec  !cpos_231  self.derivative_tuple_160.pos
           ; cpos_231 := (+) !cpos_231  1) ;
          (Zls.set cstate_228.cvec  !cpos_231  self.derivative_tuple_159.pos
           ; cpos_231 := (+) !cpos_231  1) ;
          (Zls.set cstate_228.cvec  !cpos_231  self.derivative_tuple_158.pos
           ; cpos_231 := (+) !cpos_231  1)) ;
         ((self.next_175.zin <- false) ;
          (self.next_174.zin <- false) ; (self.next_173.zin <- false)))
        else (((self.next_175.zin <- Zls.get_zin cstate_228.zinvec  !zpos_232
                ; zpos_232 := (+) !zpos_232  1) ;
               (self.next_174.zin <- Zls.get_zin cstate_228.zinvec  !zpos_232
                ; zpos_232 := (+) !zpos_232  1) ;
               (self.next_173.zin <- Zls.get_zin cstate_228.zinvec  !zpos_232
                ; zpos_232 := (+) !zpos_232  1)) ;
              zpos_232 := zindex_230 ;
              ((Zls.set cstate_228.zoutvec  !zpos_232  self.next_175.zout ;
                zpos_232 := (+) !zpos_232  1) ;
               (Zls.set cstate_228.zoutvec  !zpos_232  self.next_174.zout ;
                zpos_232 := (+) !zpos_232  1) ;
               (Zls.set cstate_228.zoutvec  !zpos_232  self.next_173.zout ;
                zpos_232 := (+) !zpos_232  1)) ;
              ((Zls.set cstate_228.dvec 
                        !cpos_231  self.derivative_tuple_161.der ;
                cpos_231 := (+) !cpos_231  1) ;
               (Zls.set cstate_228.dvec 
                        !cpos_231  self.derivative_tuple_160.der ;
                cpos_231 := (+) !cpos_231  1) ;
               (Zls.set cstate_228.dvec 
                        !cpos_231  self.derivative_tuple_159.der ;
                cpos_231 := (+) !cpos_231  1) ;
               (Zls.set cstate_228.dvec 
                        !cpos_231  self.derivative_tuple_158.der ;
                cpos_231 := (+) !cpos_231  1)))) ; result_233)):unit) in 
  let main_reset self  =
    (self.i_176 <- true:unit) in
  Node { alloc = main_alloc; step = main_step ; reset = main_reset }

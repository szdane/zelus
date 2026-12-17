(* The Zelus compiler, version 2.2-dev
  (2026-12-9-19:14) *)
open Ztypes
let r = 1.

let dt = 0.1

let kp = 2.

let ki = 1.

let kd = 0.5

type ('e , 'd , 'c , 'b , 'a) _exec =
  { mutable xk1_163 : 'e ;
    mutable integralk1_159 : 'd ;
    mutable errork1_156 : 'c ;
    mutable energyk1bound_145 : 'b ; mutable derivativek1_141 : 'a }

let exec  = 
  
  let exec_alloc _ =
    ();
    { xk1_163 = (42.:float) ;
      integralk1_159 = (42.:float) ;
      errork1_156 = (42.:float) ;
      energyk1bound_145 = (42.:float) ; derivativek1_141 = (42.:float) } in
  let exec_reset self  =
    ((self.derivativek1_141 <- 0. ;
      self.integralk1_159 <- 0. ;
      self.errork1_156 <- 1. ;
      self.xk1_163 <- 0. ; self.energyk1bound_145 <- 1.1375):unit) in 
  let exec_step self () =
    ((let (l_165:float) = self.derivativek1_141 in
      let ((derivativek_140:float): float) = l_165 in
      let (l_168:float) = self.integralk1_159 in
      let ((integralk_158:float): float) = l_168 in
      let (l_167:float) = self.errork1_156 in
      let ((errork_155:float): float) = l_167 in
      let ((uk_161:float): float) =
          (-.) ((+.) (( *. ) kp  errork_155)  (( *. ) ki  integralk_158)) 
               (( *. ) kd  derivativek_140) in
      let (l_169:float) = self.xk1_163 in
      let ((xk_162:float): float) = l_169 in
      let ((copy_218:float): float) = (+.) xk_162  (( *. ) uk_161  dt) in
      self.xk1_163 <- copy_218 ;
      (let ((copy_217:float): float) = (-.) r  self.xk1_163 in
       self.errork1_156 <- copy_217 ;
       (let ((copy_216:float): float) =
            (+.) integralk_158  (( *. ) self.errork1_156  dt) in
        self.integralk1_159 <- copy_216 ;
        (let ((copy_215:float): float) =
             (/.) ((-.) self.errork1_156  errork_155)  dt in
         self.derivativek1_141 <- copy_215 ;
         (let ((energyk1_144:float): float) =
              (+.) ((+.) ((+.) (( *. ) (( *. ) 1.1375  self.errork1_156) 
                                       self.errork1_156) 
                               (( *. ) (( *. ) 1.25  self.integralk1_159) 
                                       self.integralk1_159)) 
                         (( *. ) (( *. ) 0.05  self.derivativek1_141) 
                                 self.derivativek1_141)) 
                   (( *. ) self.errork1_156  self.integralk1_159) in
          let ((copy_214:float): float) = energyk1_144 in
          let (l_166:float) = self.energyk1bound_145 in
          self.energyk1bound_145 <- copy_214 ;
          (let ((xkbound_164:float): float) = xk_162 in
           let ((derivativek1dev_142:float): float) =
               (+.) ((-.) (( *. ) (-2.)  errork_155)  integralk_158) 
                    (( *. ) 0.5  derivativek_140) in
           let ((energyk1p3_150:float): float) =
               ( *. ) (( *. ) 0.05  derivativek1dev_142)  derivativek1dev_142 in
           let ((energyk1p3dev_151:float): float) = energyk1p3_150 in
           let ((integralk1dev_160:float): float) =
               (+.) ((+.) (( *. ) 0.08  errork_155) 
                          (( *. ) 0.99  integralk_158)) 
                    (( *. ) 0.005  derivativek_140) in
           let ((energyk1p2_148:float): float) =
               ( *. ) (( *. ) 1.25  integralk1dev_160)  integralk1dev_160 in
           let ((energyk1p2dev_149:float): float) = energyk1p2_148 in
           let ((errork1dev_157:float): float) =
               (+.) ((-.) (( *. ) 0.8  errork_155) 
                          (( *. ) 0.1  integralk_158)) 
                    (( *. ) 0.05  derivativek_140) in
           let ((energyk1p1_146:float): float) =
               ( *. ) (( *. ) 1.1375  errork1dev_157)  errork1dev_157 in
           let ((energyk1p1dev_147:float): float) = energyk1p1_146 in
           let ((energyk1p4_152:float): float) =
               ( *. ) errork1dev_157  integralk1dev_160 in
           let ((energyk1p4dev_153:float): float) = energyk1p4_152 in
           let ((energyk1v2_154:float): float) = energyk1_144 in
           let ((energyk_143:float): float) = l_166 in
           (xk_162 , uk_161 , errork_155 , integralk_158 , derivativek_140))))))):
    float * float * float * float * float) in
  Node { alloc = exec_alloc; reset = exec_reset ; step = exec_step }
type ('j , 'i , 'h , 'g , 'f , 'e , 'd , 'c , 'b , 'a) _main =
  { mutable major_171 : 'j ;
    mutable h_178 : 'i ;
    mutable i_176 : 'h ;
    mutable h_174 : 'g ;
    mutable result_173 : 'f ;
    mutable xk1_207 : 'e ;
    mutable integralk1_203 : 'd ;
    mutable errork1_200 : 'c ;
    mutable energyk1bound_189 : 'b ; mutable derivativek1_185 : 'a }

let main (cstate_224:Ztypes.cstate) = 
  
  let main_alloc _ =
    ();
    { major_171 = false ;
      h_178 = 42. ;
      i_176 = (false:bool) ;
      h_174 = (42.:float) ;
      result_173 = (():unit) ;
      xk1_207 = (42.:float) ;
      integralk1_203 = (42.:float) ;
      errork1_200 = (42.:float) ;
      energyk1bound_189 = (42.:float) ; derivativek1_185 = (42.:float) } in
  let main_step self ((time_170:float) , ()) =
    ((self.major_171 <- cstate_224.major ;
      (let (result_229:unit) =
           let h_177 = ref (infinity:float) in
           (if self.i_176 then self.h_174 <- (+.) time_170  0.) ;
           (let (z_175:bool) =
                (&&) self.major_171  ((>=) time_170  self.h_174) in
            self.h_174 <- (if z_175 then (+.) self.h_174  0.1 else self.h_174)
            ;
            h_177 := min !h_177  self.h_174 ;
            self.h_178 <- !h_177 ;
            self.i_176 <- false ;
            (let (trigger_172:zero) = z_175 in
             (begin match trigger_172 with
                    | true ->
                        let () = () in
                        let (l_209:float) = self.derivativek1_185 in
                        let ((derivativek_184:float): float) = l_209 in
                        let (l_212:float) = self.integralk1_203 in
                        let ((integralk_202:float): float) = l_212 in
                        let (l_211:float) = self.errork1_200 in
                        let ((errork_199:float): float) = l_211 in
                        let ((uk_205:float): float) =
                            (-.) ((+.) (( *. ) kp  errork_199) 
                                       (( *. ) ki  integralk_202)) 
                                 (( *. ) kd  derivativek_184) in
                        let (l_213:float) = self.xk1_207 in
                        let ((xk_206:float): float) = l_213 in
                        let ((copy_223:float): float) =
                            (+.) xk_206  (( *. ) uk_205  dt) in
                        self.xk1_207 <- copy_223 ;
                        (let ((copy_222:float): float) = (-.) r  self.xk1_207 in
                         self.errork1_200 <- copy_222 ;
                         (let ((copy_221:float): float) =
                              (+.) integralk_202 
                                   (( *. ) self.errork1_200  dt) in
                          self.integralk1_203 <- copy_221 ;
                          (let ((copy_220:float): float) =
                               (/.) ((-.) self.errork1_200  errork_199)  dt in
                           self.derivativek1_185 <- copy_220 ;
                           (let ((energyk1_188:float): float) =
                                (+.) ((+.) ((+.) (( *. ) (( *. ) 1.1375 
                                                                 self.errork1_200)
                                                          self.errork1_200) 
                                                 (( *. ) (( *. ) 1.25 
                                                                 self.integralk1_203)
                                                          self.integralk1_203))
                                           
                                           (( *. ) (( *. ) 0.05 
                                                           self.derivativek1_185)
                                                    self.derivativek1_185)) 
                                     (( *. ) self.errork1_200 
                                             self.integralk1_203) in
                            let ((copy_219:float): float) = energyk1_188 in
                            let (l_210:float) = self.energyk1bound_189 in
                            self.energyk1bound_189 <- copy_219 ;
                            (let ((xkbound_208:float): float) = xk_206 in
                             let ((derivativek1dev_186:float): float) =
                                 (+.) ((-.) (( *. ) (-2.)  errork_199) 
                                            integralk_202) 
                                      (( *. ) 0.5  derivativek_184) in
                             let ((energyk1p3_194:float): float) =
                                 ( *. ) (( *. ) 0.05  derivativek1dev_186) 
                                        derivativek1dev_186 in
                             let ((energyk1p3dev_195:float): float) =
                                 energyk1p3_194 in
                             let ((integralk1dev_204:float): float) =
                                 (+.) ((+.) (( *. ) 0.08  errork_199) 
                                            (( *. ) 0.99  integralk_202)) 
                                      (( *. ) 0.005  derivativek_184) in
                             let ((energyk1p2_192:float): float) =
                                 ( *. ) (( *. ) 1.25  integralk1dev_204) 
                                        integralk1dev_204 in
                             let ((energyk1p2dev_193:float): float) =
                                 energyk1p2_192 in
                             let ((errork1dev_201:float): float) =
                                 (+.) ((-.) (( *. ) 0.8  errork_199) 
                                            (( *. ) 0.1  integralk_202)) 
                                      (( *. ) 0.05  derivativek_184) in
                             let ((energyk1p1_190:float): float) =
                                 ( *. ) (( *. ) 1.1375  errork1dev_201) 
                                        errork1dev_201 in
                             let ((energyk1p1dev_191:float): float) =
                                 energyk1p1_190 in
                             let ((energyk1p4_196:float): float) =
                                 ( *. ) errork1dev_201  integralk1dev_204 in
                             let ((energyk1p4dev_197:float): float) =
                                 energyk1p4_196 in
                             let ((energyk1v2_198:float): float) =
                                 energyk1_188 in
                             let ((energyk_187:float): float) = l_210 in
                             let (derivativek_179:float) = derivativek_184 in
                             let (integralk_181:float) = integralk_202 in
                             let (errork_180:float) = errork_199 in
                             let (uk_182:float) = uk_205 in
                             let (xk_183:float) = xk_206 in
                             let _ = print_float xk_183 in
                             let _ = print_string "," in
                             let _ = print_float uk_182 in
                             let _ = print_string "," in
                             let _ = print_float errork_180 in
                             let _ = print_string "," in
                             let _ = print_float integralk_181 in
                             let _ = print_string "," in
                             let _ = print_float derivativek_179 in
                             self.result_173 <- print_newline ())))))
                    | _ -> self.result_173 <- ()  end) ; self.result_173)) in
       cstate_224.horizon <- min cstate_224.horizon  self.h_178 ; result_229)):
    unit) in 
  let main_reset self  =
    ((self.i_176 <- true ;
      self.derivativek1_185 <- 0. ;
      self.integralk1_203 <- 0. ;
      self.errork1_200 <- 1. ;
      self.xk1_207 <- 0. ; self.energyk1bound_189 <- 1.1375):unit) in
  Node { alloc = main_alloc; step = main_step ; reset = main_reset }

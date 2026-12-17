(* The Zelus compiler, version 2.2-dev
  (2026-12-15-15:53) *)
open Ztypes
let r = 25.

let dt = 0.1

let c = 0.05

let kp = 2.

let ki = 0.1

let v0 = 0.

let error0 = (-.) r  v0

type ('e , 'd , 'c , 'b , 'a) _exec =
  { mutable i_116 : 'e ;
    mutable vk1_110 : 'd ;
    mutable integralk1_106 : 'c ;
    mutable errork1_103 : 'b ; mutable energyk1_100 : 'a }

let exec  = 
  
  let exec_alloc _ =
    ();
    { i_116 = (false:bool) ;
      vk1_110 = (42.:float) ;
      integralk1_106 = (42.:float) ;
      errork1_103 = (42.:float) ; energyk1_100 = (42.:float) } in
  let exec_reset self  =
    ((self.integralk1_106 <- 0. ; self.i_116 <- true):unit) in 
  let exec_step self () =
    ((let (l_114:float) = self.integralk1_106 in
      let ((integralk_105:float): float) = l_114 in
      (if self.i_116 then self.errork1_103 <- error0) ;
      (let (l_113:float) = self.errork1_103 in
       let ((errork_102:float): float) = l_113 in
       let ((uk_108:float): float) =
           (+.) (( *. ) kp  errork_102)  (( *. ) ki  integralk_105) in
       (if self.i_116 then self.vk1_110 <- v0) ;
       (let (l_115:float) = self.vk1_110 in
        let ((vk_109:float): float) = l_115 in
        let ((copy_153:float): float) =
            (+.) vk_109  (( *. ) ((-.) uk_108  (( *. ) c  vk_109))  dt) in
        self.vk1_110 <- copy_153 ;
        (let ((copy_152:float): float) = (-.) r  self.vk1_110 in
         self.errork1_103 <- copy_152 ;
         (let ((copy_151:float): float) =
              (+.) integralk_105  (( *. ) self.errork1_103  dt) in
          self.integralk1_106 <- copy_151 ;
          (let ((copy_150:float): float) =
               (+.) (( *. ) (( *. ) 1.  self.errork1_103)  self.errork1_103) 
                    (( *. ) (( *. ) 0.1 
                                    ((-.) self.integralk1_106 
                                          ((/.) (( *. ) c  r)  ki))) 
                            ((-.) self.integralk1_106 
                                  ((/.) (( *. ) c  r)  ki))) in
           let ((en0_98:float): float) =
               (+.) (( *. ) (( *. ) 1.  error0)  error0) 
                    (( *. ) (( *. ) 0.1  ((/.) (( *. ) c  r)  ki)) 
                            ((/.) (( *. ) c  r)  ki)) in
           (if self.i_116 then self.energyk1_100 <- en0_98) ;
           (let (l_112:float) = self.energyk1_100 in
            self.energyk1_100 <- copy_150 ;
            self.i_116 <- false ;
            (let ((vkbound_111:float): float) = vk_109 in
             let ((istar_107:float): float) = (/.) (( *. ) c  r)  ki in
             let ((bnd_97:float): float) =
                 (/.) ((+.) ((/.) en0_98  1.) 
                            (( ** ) ((+.) ((+.) (abs_float error0) 
                                                (( *. ) ((/.) ((+.) 1. 
                                                                    (
                                                                    (/.) 
                                                                    0.1  1.))
                                                               2.) 
                                                        (abs_float istar_107)))
                                           0.1)  2.)) 
                      (( *. ) 2. 
                              ((+.) ((+.) (abs_float error0) 
                                          (( *. ) ((/.) ((+.) 1. 
                                                              ((/.) 0.1  1.))
                                                         2.) 
                                                  (abs_float istar_107))) 
                                    0.1)) in
             let ((errorkkbound_104:float): float) =
                 ( *. ) errork_102  errork_102 in
             let ((energykv2_101:float): float) =
                 (+.) (( *. ) errork_102  errork_102) 
                      (( *. ) (( *. ) 0.1 
                                      ((-.) integralk_105 
                                            ((/.) (( *. ) c  r)  ki))) 
                              ((-.) integralk_105  ((/.) (( *. ) c  r)  ki))) in
             let ((energyk_99:float): float) = l_112 in
             (vk_109 , uk_108 , errork_102 , integralk_105))))))))):float *
                                                                    float *
                                                                    float *
                                                                    float) in
  Node { alloc = exec_alloc; reset = exec_reset ; step = exec_step }
type ('j , 'i , 'h , 'g , 'f , 'e , 'd , 'c , 'b , 'a) _main =
  { mutable major_118 : 'j ;
    mutable h_125 : 'i ;
    mutable i_123 : 'h ;
    mutable h_121 : 'g ;
    mutable result_120 : 'f ;
    mutable i_149 : 'e ;
    mutable vk1_143 : 'd ;
    mutable integralk1_139 : 'c ;
    mutable errork1_136 : 'b ; mutable energyk1_133 : 'a }

let main (cstate_158:Ztypes.cstate) = 
  
  let main_alloc _ =
    ();
    { major_118 = false ;
      h_125 = 42. ;
      i_123 = (false:bool) ;
      h_121 = (42.:float) ;
      result_120 = (():unit) ;
      i_149 = (false:bool) ;
      vk1_143 = (42.:float) ;
      integralk1_139 = (42.:float) ;
      errork1_136 = (42.:float) ; energyk1_133 = (42.:float) } in
  let main_step self ((time_117:float) , ()) =
    ((self.major_118 <- cstate_158.major ;
      (let (result_163:unit) =
           let h_124 = ref (infinity:float) in
           (if self.i_123 then self.h_121 <- (+.) time_117  0.) ;
           (let (z_122:bool) =
                (&&) self.major_118  ((>=) time_117  self.h_121) in
            self.h_121 <- (if z_122 then (+.) self.h_121  0.1 else self.h_121)
            ;
            h_124 := min !h_124  self.h_121 ;
            self.h_125 <- !h_124 ;
            self.i_123 <- false ;
            (let (trigger_119:zero) = z_122 in
             (begin match trigger_119 with
                    | true ->
                        let ((en0_131:float): float) =
                            (+.) (( *. ) (( *. ) 1.  error0)  error0) 
                                 (( *. ) (( *. ) 0.1 
                                                 ((/.) (( *. ) c  r)  ki)) 
                                         ((/.) (( *. ) c  r)  ki)) in
                        (if self.i_149 then self.energyk1_133 <- en0_131) ;
                        (if self.i_149 then self.errork1_136 <- error0) ;
                        (if self.i_149 then self.vk1_143 <- v0) ;
                        self.i_149 <- false ;
                        (let () = () in
                         let (l_147:float) = self.integralk1_139 in
                         let ((integralk_138:float): float) = l_147 in
                         let (l_146:float) = self.errork1_136 in
                         let ((errork_135:float): float) = l_146 in
                         let ((uk_141:float): float) =
                             (+.) (( *. ) kp  errork_135) 
                                  (( *. ) ki  integralk_138) in
                         let (l_148:float) = self.vk1_143 in
                         let ((vk_142:float): float) = l_148 in
                         let ((copy_157:float): float) =
                             (+.) vk_142 
                                  (( *. ) ((-.) uk_141  (( *. ) c  vk_142)) 
                                          dt) in
                         self.vk1_143 <- copy_157 ;
                         (let ((copy_156:float): float) =
                              (-.) r  self.vk1_143 in
                          self.errork1_136 <- copy_156 ;
                          (let ((copy_155:float): float) =
                               (+.) integralk_138 
                                    (( *. ) self.errork1_136  dt) in
                           self.integralk1_139 <- copy_155 ;
                           (let ((copy_154:float): float) =
                                (+.) (( *. ) (( *. ) 1.  self.errork1_136) 
                                             self.errork1_136) 
                                     (( *. ) (( *. ) 0.1 
                                                     ((-.) self.integralk1_139
                                                           
                                                           ((/.) (( *. ) c  r)
                                                                  ki))) 
                                             ((-.) self.integralk1_139 
                                                   ((/.) (( *. ) c  r)  ki))) in
                            let (l_145:float) = self.energyk1_133 in
                            self.energyk1_133 <- copy_154 ;
                            (let ((vkbound_144:float): float) = vk_142 in
                             let ((istar_140:float): float) =
                                 (/.) (( *. ) c  r)  ki in
                             let ((bnd_130:float): float) =
                                 (/.) ((+.) ((/.) en0_131  1.) 
                                            (( ** ) ((+.) ((+.) (abs_float 
                                                                   error0) 
                                                                (( *. ) 
                                                                   ((/.) 
                                                                    (
                                                                    (+.) 
                                                                    1. 
                                                                    (
                                                                    (/.) 
                                                                    0.1  1.))
                                                                     
                                                                    2.) 
                                                                   (abs_float 
                                                                    istar_140)))
                                                           0.1)  2.)) 
                                      (( *. ) 2. 
                                              ((+.) ((+.) (abs_float error0) 
                                                          (( *. ) ((/.) 
                                                                    (
                                                                    (+.) 
                                                                    1. 
                                                                    (
                                                                    (/.) 
                                                                    0.1  1.))
                                                                     
                                                                    2.) 
                                                                  (abs_float 
                                                                    istar_140)))
                                                     0.1)) in
                             let ((errorkkbound_137:float): float) =
                                 ( *. ) errork_135  errork_135 in
                             let ((energykv2_134:float): float) =
                                 (+.) (( *. ) errork_135  errork_135) 
                                      (( *. ) (( *. ) 0.1 
                                                      ((-.) integralk_138 
                                                            ((/.) (( *. ) 
                                                                    c  r)  
                                                                  ki))) 
                                              ((-.) integralk_138 
                                                    ((/.) (( *. ) c  r)  ki))) in
                             let ((energyk_132:float): float) = l_145 in
                             let (integralk_127:float) = integralk_138 in
                             let (errork_126:float) = errork_135 in
                             let (uk_128:float) = uk_141 in
                             let (vk_129:float) = vk_142 in
                             let _ = print_float vk_129 in
                             let _ = print_string "," in
                             let _ = print_float uk_128 in
                             let _ = print_string "," in
                             let _ = print_float errork_126 in
                             let _ = print_string "," in
                             let _ = print_float integralk_127 in
                             self.result_120 <- print_newline ())))))
                    | _ -> self.result_120 <- ()  end) ; self.result_120)) in
       cstate_158.horizon <- min cstate_158.horizon  self.h_125 ; result_163)):
    unit) in 
  let main_reset self  =
    ((self.i_123 <- true ; self.i_149 <- true ; self.integralk1_139 <- 0.):
    unit) in
  Node { alloc = main_alloc; step = main_step ; reset = main_reset }

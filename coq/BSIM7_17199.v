(* BSIM7_17199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25963431549 ops=24013182 p=5 *)
Lemma bsim_17199_00 : halts (TM_from_str "1RB---_1LC0RE_1RG0LD_0RE1LA_0RF0RD_1RB1LB_1LF0LG") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 24013198). vm_cast_no_check (eq_refl (Some true)). Qed.

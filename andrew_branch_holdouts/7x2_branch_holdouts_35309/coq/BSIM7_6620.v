(* BSIM7_6620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3906978587947391 ops=143737406 p=8 *)
Lemma bsim_6620_00 : halts (TM_from_str "1RB0RB_1LC1RE_0LF1RD_0RG1LB_0RB1RC_1LA0LD_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 143737422). vm_cast_no_check (eq_refl (Some true)). Qed.

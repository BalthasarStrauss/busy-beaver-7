(* BSIM7_2229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26597448989 ops=11432097 p=12 *)
Lemma bsim_2229_00 : halts (TM_from_str "1RB0LF_1LC0RD_0LG0LD_1RE1RA_1LA0RB_1LE---_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11432113). vm_cast_no_check (eq_refl (Some true)). Qed.

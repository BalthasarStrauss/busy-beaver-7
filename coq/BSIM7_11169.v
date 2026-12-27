(* BSIM7_11169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86257409212610 ops=45388243 p=7 *)
Lemma bsim_11169_00 : halts (TM_from_str "1RB1LA_0RC0RG_1RD0LF_1RE0RA_1LF0LB_1LC0LF_0RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 45388259). vm_cast_no_check (eq_refl (Some true)). Qed.

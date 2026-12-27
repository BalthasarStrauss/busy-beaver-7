(* BSIM7_2132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63846484874224 ops=30200601 p=12 *)
Lemma bsim_2132_00 : halts (TM_from_str "1RB0RB_1RC1RG_0RD0LD_1LE1LG_0LF0RC_0RB1LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30200617). vm_cast_no_check (eq_refl (Some true)). Qed.

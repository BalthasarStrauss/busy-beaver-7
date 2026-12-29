(* BSIM7_15455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776717539320 ops=20372659 p=12 *)
Lemma bsim_15455_00 : halts (TM_from_str "1RB1RC_1RC1LE_1RD1RG_0LE1RA_1LF0LB_0RA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20372675). vm_cast_no_check (eq_refl (Some true)). Qed.

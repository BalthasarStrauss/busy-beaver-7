(* BSIM7_9957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=277441258997470 ops=43507831 p=12 *)
Lemma bsim_9957_00 : halts (TM_from_str "1RB1RA_1LB0RC_0RF1RD_1LE0RF_0LC0LE_1LG1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43507847). vm_cast_no_check (eq_refl (Some true)). Qed.

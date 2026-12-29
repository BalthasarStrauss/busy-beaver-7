(* BSIM7_4018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=337336355202552 ops=38991612 p=12 *)
Lemma bsim_4018_00 : halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_0RG1RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38991628). vm_cast_no_check (eq_refl (Some true)). Qed.

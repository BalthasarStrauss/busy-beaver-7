(* BSIM7_10332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122009680928895 ops=44042694 p=8 *)
Lemma bsim_10332_00 : halts (TM_from_str "1RB0RA_0LC1RF_1LD1RC_1RA0LE_0RB1RG_0RC0RE_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44042710). vm_cast_no_check (eq_refl (Some true)). Qed.

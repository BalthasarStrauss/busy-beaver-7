(* BSIM7_1271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70350264922408 ops=20810095 p=12 *)
Lemma bsim_1271_00 : halts (TM_from_str "1RB0LF_0RC0RA_0RD1RF_1LD1LE_1RB0LE_1RG1RC_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20810111). vm_cast_no_check (eq_refl (Some true)). Qed.

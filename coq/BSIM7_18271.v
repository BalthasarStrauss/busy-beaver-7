(* BSIM7_18271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88666168142762 ops=21034020 p=9 *)
Lemma bsim_18271_00 : halts (TM_from_str "1RB---_1RC0RF_0LD0RA_1RD1LE_1LD0LC_1RG0RE_0RB0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21034036). vm_cast_no_check (eq_refl (Some true)). Qed.

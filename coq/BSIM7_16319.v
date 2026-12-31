(* BSIM7_16319.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20602291430000 ops=21307008 p=12 *)
Lemma bsim_16319_00 : halts (TM_from_str "1RB0RA_1RC1RA_1LD1LE_0RB1RC_---0LF_1RD1LG_0LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21307024). vm_cast_no_check (eq_refl (Some true)). Qed.

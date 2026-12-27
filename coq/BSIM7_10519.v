(* BSIM7_10519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=434730449195958 ops=44803437 p=8 *)
Lemma bsim_10519_00 : halts (TM_from_str "1RB1RF_0RC1RD_0LD0RA_1LE0RG_1RA0LE_0LE0RE_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44803453). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_18882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63888896350386 ops=20122919 p=12 *)
Lemma bsim_18882_00 : halts (TM_from_str "1RB0LF_0RC1RG_1LD1RA_0RE0LD_1LC1RE_1RC0RF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20122935). vm_cast_no_check (eq_refl (Some true)). Qed.

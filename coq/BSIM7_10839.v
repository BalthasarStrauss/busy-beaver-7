(* BSIM7_10839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42334475508872 ops=45554973 p=6 *)
Lemma bsim_10839_00 : halts (TM_from_str "1RB0RC_1RC1RE_1LA1LD_0LC1LC_1RC1RF_1RG0RF_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45554989). vm_cast_no_check (eq_refl (Some true)). Qed.

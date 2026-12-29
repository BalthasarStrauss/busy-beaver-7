(* BSIM7_14716.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14716) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68123555000 ops=25649300 p=12 *)
Lemma bsim_14716_00 : halts (TM_from_str "1RB0RE_0RC1RE_1RD1LC_0RE1RF_1LE0LC_0RG0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25649316). vm_cast_no_check (eq_refl (Some true)). Qed.

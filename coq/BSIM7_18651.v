(* BSIM7_18651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54958228002 ops=24195873 p=12 *)
Lemma bsim_18651_00 : halts (TM_from_str "1RB1RG_1RC1LG_1RD0RE_1LE1LG_1RF1LE_---0RB_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24195889). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_10828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210310805918195 ops=45520360 p=12 *)
Lemma bsim_10828_00 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RE0RG_1RB1RF_---0RE_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45520376). vm_cast_no_check (eq_refl (Some true)). Qed.

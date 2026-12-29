(* BSIM7_12149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20222055956116 ops=28617594 p=3 *)
Lemma bsim_12149_00 : halts (TM_from_str "1RB0RE_1LC1RD_0LE1LD_1LC1RG_1RF0LB_0RA1LA_---0LC") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 28617610). vm_cast_no_check (eq_refl (Some true)). Qed.

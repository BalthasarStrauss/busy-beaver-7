(* BSIM7_10976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76720519127256 ops=46412711 p=10 *)
Lemma bsim_10976_00 : halts (TM_from_str "1RB0RE_0LC1LB_1RD1LB_1RA0RC_0RC1RF_0RG1RA_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46412727). vm_cast_no_check (eq_refl (Some true)). Qed.

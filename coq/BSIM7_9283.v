(* BSIM7_9283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=685396079527222 ops=41646320 p=12 *)
Lemma bsim_9283_00 : halts (TM_from_str "1RB1RD_0RC1LA_0RD1RC_1LD1RE_0RB1RF_---1LG_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41646336). vm_cast_no_check (eq_refl (Some true)). Qed.

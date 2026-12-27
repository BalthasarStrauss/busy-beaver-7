(* BSIM7_5385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=270529271211 ops=24301270 p=4 *)
Lemma bsim_5385_00 : halts (TM_from_str "1RB0LG_0RC0RE_1RD0RE_0LB---_1RF0RA_1RG0RA_1LA1LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24301286). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_10079.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10079) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28125185763317 ops=22366724 p=12 *)
Lemma bsim_10079_00 : halts (TM_from_str "1RB0RE_1RC---_1RD1LA_0RE0LG_1RF0RG_1RG0RA_0LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22366740). vm_cast_no_check (eq_refl (Some true)). Qed.

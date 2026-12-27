(* BSIM7_4204.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=224873086263 ops=26290972 p=6 *)
Lemma bsim_4204_00 : halts (TM_from_str "1RB1LC_1RC1RG_0RD1LF_0RE1RB_1LB---_1LG1LA_0RB0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26290988). vm_cast_no_check (eq_refl (Some true)). Qed.

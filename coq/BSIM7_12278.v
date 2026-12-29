(* BSIM7_12278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101054882836179 ops=23907253 p=12 *)
Lemma bsim_12278_00 : halts (TM_from_str "1RB1LD_1RC0LB_0RD1RF_1RE1LA_1LC1LA_---0RG_1LG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23907269). vm_cast_no_check (eq_refl (Some true)). Qed.

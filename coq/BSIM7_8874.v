(* BSIM7_8874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25042027881 ops=40881170 p=8 *)
Lemma bsim_8874_00 : halts (TM_from_str "1RB0LC_1LA1RB_0LB0RD_1RE---_1RF0RE_0LB0RG_1RE0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40881186). vm_cast_no_check (eq_refl (Some true)). Qed.

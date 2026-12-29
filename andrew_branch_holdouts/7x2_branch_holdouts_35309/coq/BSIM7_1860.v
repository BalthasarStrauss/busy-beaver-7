(* BSIM7_1860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=704616298 ops=6702442 p=11 *)
Lemma bsim_1860_00 : ~ halts (TM_from_str "1RB---_1LC1RG_1LD0LC_1RE0RF_1RF0RC_1RB1RE_1RA1LB") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 6702458). vm_cast_no_check (eq_refl (Some false)). Qed.

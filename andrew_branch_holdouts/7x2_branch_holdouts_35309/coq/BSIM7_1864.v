(* BSIM7_1864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=704616298 ops=6702442 p=11 *)
Lemma bsim_1864_00 : ~ halts (TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_1RG0RC_1RA1LB_1RB---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 6702458). vm_cast_no_check (eq_refl (Some false)). Qed.

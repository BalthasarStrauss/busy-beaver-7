(* BSIM7_13163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68745334340 ops=26271466 p=12 *)
Lemma bsim_13163_00 : halts (TM_from_str "1RB0RE_0LC0LG_1RE1RD_1LA0RC_1LG1LF_1LD---_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26271482). vm_cast_no_check (eq_refl (Some true)). Qed.

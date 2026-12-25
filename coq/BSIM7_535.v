(* BSIM7_535.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36598265036 ops=26770692 p=12 *)
Lemma bsim_535_00 : halts (TM_from_str "1RB1LF_1LC1RD_1LA0LB_0RE0RC_1LC1RD_0LG0LD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26770708). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36598265036 ops=26770692 p=12 *)
Lemma bsim_535_01 : halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_1LC1RE_0RD0RC_0LG0LE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26770708). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68745143552 ops=26841349 p=12 *)
Lemma bsim_535_02 : halts (TM_from_str "1RB1LC_1LA1RB_0RD0RE_1LA1LD_1LF1RC_1LG1LD_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26841365). vm_cast_no_check (eq_refl (Some true)). Qed.

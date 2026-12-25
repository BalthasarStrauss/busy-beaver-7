(* BSIM7_848.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965049572066 ops=46514925 p=8 *)
Lemma bsim_848_00 : halts (TM_from_str "1RB---_0RC1LD_1RD0LE_0RE0RG_1LF0RA_1LG0LF_1RD0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46514941). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4965058748800 ops=46514925 p=8 *)
Lemma bsim_848_01 : halts (TM_from_str "1RB---_0RC1LG_1RD0LE_0RE0RC_1LF0RA_1LC0LF_0RD1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46514941). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49758084993262 ops=46555166 p=12 *)
Lemma bsim_848_02 : halts (TM_from_str "1RB0RA_1LC0RA_0LF0LD_0RE0RF_0LB0RG_1RD0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46555182). vm_cast_no_check (eq_refl (Some true)). Qed.

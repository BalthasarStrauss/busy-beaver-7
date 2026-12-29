(* BSIM7_105.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=10760584681 ops=463484 p=12 *)
Lemma bsim_105_00 : ~ halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=10760584686 ops=463484 p=12 *)
Lemma bsim_105_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760584688 ops=463484 p=12 *)
Lemma bsim_105_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

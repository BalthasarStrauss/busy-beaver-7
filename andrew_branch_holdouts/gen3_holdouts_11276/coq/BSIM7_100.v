(* BSIM7_100.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10760584687 ops=463484 p=12 *)
Lemma bsim_100_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE0LG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760584690 ops=463484 p=12 *)
Lemma bsim_100_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE0LG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760584687 ops=463484 p=12 *)
Lemma bsim_100_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE0LG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

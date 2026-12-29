(* BSIM7_742.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123126464934 ops=1507568 p=12 *)
Lemma bsim_742_00 : halts (TM_from_str "1RB0LA_1LC0RG_1RE1LD_0LB0LG_0LF0RE_0RC1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507584). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126464926 ops=1507568 p=12 *)
Lemma bsim_742_01 : halts (TM_from_str "1RB1LB_1LC0RG_1RE1LD_0LB0LG_0LF0RE_0RC1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507584). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126464928 ops=1507568 p=12 *)
Lemma bsim_742_02 : halts (TM_from_str "1RB1LD_1LC0RG_1RE1LD_0LB0LG_0LF0RE_0RC1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507584). vm_cast_no_check (eq_refl (Some true)). Qed.

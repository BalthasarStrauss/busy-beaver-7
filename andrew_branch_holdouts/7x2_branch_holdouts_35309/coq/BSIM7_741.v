(* BSIM7_741.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123126464916 ops=1507566 p=12 *)
Lemma bsim_741_00 : halts (TM_from_str "1RB1LC_1LC0RG_1RE1LD_0LB0LG_0LF0RE_0RC1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126464924 ops=1507566 p=12 *)
Lemma bsim_741_01 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1RE0RB_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126464926 ops=1507566 p=12 *)
Lemma bsim_741_02 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1RE1LA_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

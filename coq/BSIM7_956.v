(* BSIM7_956.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760703816779 ops=22525596 p=12 *)
Lemma bsim_956_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LE1RD_---0LB_1LF1RD_0LG1LA_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52257428322544 ops=22531384 p=9 *)
Lemma bsim_956_01 : halts (TM_from_str "1RB0LA_0RC0RD_1LD1RD_1LE0RA_---0LF_1LG0LA_1LB1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22531400). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27366298715715 ops=22563200 p=12 *)
Lemma bsim_956_02 : halts (TM_from_str "1RB0RA_1LC0LC_0LD0RD_1RA1LE_1LC0LF_1LG---_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22563216). vm_cast_no_check (eq_refl (Some true)). Qed.

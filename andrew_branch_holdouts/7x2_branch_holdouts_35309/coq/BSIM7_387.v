(* BSIM7_387.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27025998527 ops=706060 p=12 *)
Lemma bsim_387_00 : halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1RA0LA_1RF0RE_1LA0RB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706076). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269705224 ops=706060 p=12 *)
Lemma bsim_387_01 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA0LG_1RF0RE_1LA0RB_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706076). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269705222 ops=706060 p=12 *)
Lemma bsim_387_02 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA1LG_1RF0RE_1LA0RB_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706076). vm_cast_no_check (eq_refl (Some true)). Qed.

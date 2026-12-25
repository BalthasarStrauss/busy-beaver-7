(* BSIM7_344.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=512671136871 ops=49903778 p=12 *)
Lemma bsim_344_00 : halts (TM_from_str "1RB1LG_0LC1RB_1RE0RD_1RC0RD_0LF1LE_0LB1LA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49903794). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=232885270421262 ops=54059753 p=9 *)
Lemma bsim_344_01 : halts (TM_from_str "1RB1LD_0LC1RE_---1RD_1LA0LF_1LF0RF_0RG1LA_1LB0RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 54059769). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=84412340645903 ops=60123295 p=12 *)
Lemma bsim_344_02 : halts (TM_from_str "1RB0RE_1LC0LE_0LD0LB_1RA1RB_0RG0RF_1RA---_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60123311). vm_cast_no_check (eq_refl (Some true)). Qed.

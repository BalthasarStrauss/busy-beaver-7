(* BSIM7_753.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43504887256923 ops=35223115 p=8 *)
Lemma bsim_753_00 : halts (TM_from_str "1RB1LG_1RC0RG_0RD0RB_1RE0LC_1LF0RG_0LA0LE_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35223131). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=86399540438 ops=35235801 p=12 *)
Lemma bsim_753_01 : halts (TM_from_str "1RB0RD_0LC1RA_0LE1LD_0RB1LC_1LF1LA_0RG0LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35235817). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=176921115178857 ops=35888781 p=12 *)
Lemma bsim_753_02 : halts (TM_from_str "1RB0LF_1RC1LF_1LD1RE_---1LE_0LG0LA_0LD1LE_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_637.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26062153757097 ops=22232781 p=12 *)
Lemma bsim_637_00 : halts (TM_from_str "1RB0LF_1RC0RG_1RD---_1LE1LD_0RA0LD_1RF0RE_0LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22232797). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1651428522661 ops=22271949 p=6 *)
Lemma bsim_637_01 : halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LB0LB_1RB1RC_1RA0RA_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22271965). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48096795084585 ops=22557869 p=12 *)
Lemma bsim_637_02 : halts (TM_from_str "1RB1RE_0RC---_1RD1LG_1LE1RD_0RF0RA_1LB0LB_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22557885). vm_cast_no_check (eq_refl (Some true)). Qed.

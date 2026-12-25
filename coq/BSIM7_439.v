(* BSIM7_439.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=826619871970 ops=44051532 p=12 *)
Lemma bsim_439_00 : halts (TM_from_str "1RB1RF_0LC0RG_0RE1LD_1LC1LF_0RA1RE_1LE1LB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44051548). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96357506574258 ops=57946091 p=12 *)
Lemma bsim_439_01 : halts (TM_from_str "1RB0RA_1LC0RA_0LE0LD_1LE0LF_1RB1LC_1LG---_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57946107). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=296160481365 ops=86407093 p=12 *)
Lemma bsim_439_02 : halts (TM_from_str "1RB1LA_0RC0RE_1LC0LD_1RB1RD_---1RF_1LF0LG_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86407109). vm_cast_no_check (eq_refl (Some true)). Qed.

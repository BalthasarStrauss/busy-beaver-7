(* BSIM7_698.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131396156424865 ops=32291935 p=12 *)
Lemma bsim_698_00 : halts (TM_from_str "1RB0RE_1RC1RA_1RD1RG_1LE1LD_1RF0LD_---0LB_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32291951). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74695687054 ops=32412975 p=12 *)
Lemma bsim_698_01 : halts (TM_from_str "1RB1RF_1LC0LE_0LB0LD_1RA1LD_0RA1RA_1RG0RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412991). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41500289305981 ops=32670338 p=12 *)
Lemma bsim_698_02 : halts (TM_from_str "1RB1RF_1LC1LG_1RD1LB_---1RE_0RA0LA_1RD0LE_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32670354). vm_cast_no_check (eq_refl (Some true)). Qed.

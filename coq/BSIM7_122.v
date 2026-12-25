(* BSIM7_122.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 122) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82585406756520 ops=21300622 p=12 *)
Lemma bsim_122_00 : halts (TM_from_str "1RB0RA_1RC0RB_1LD0RF_1LE0LD_1RC0RG_1RG---_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21300638). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=67484077120 ops=29720142 p=4 *)
Lemma bsim_122_01 : halts (TM_from_str "1RB1LD_1RC---_1RD1LF_1LE0LA_1RC0LD_0RG1RF_1RE0RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 29720158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=351843964160069 ops=36313528 p=10 *)
Lemma bsim_122_02 : halts (TM_from_str "1RB0LF_1RC0LC_1LD1RG_1RA1RE_1RA1LE_0LD1LA_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36313544). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_478.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=333780079176 ops=23357998 p=10 *)
Lemma bsim_478_00 : halts (TM_from_str "1RB0RD_1LC0LF_0RD1LB_0RG1RE_1RF0RB_0LC0RA_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23358014). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=167186010571897 ops=25456137 p=12 *)
Lemma bsim_478_01 : halts (TM_from_str "1RB1RF_0LC0LF_1RE1LD_0LC1LE_1RA0LD_0LG1LB_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25456153). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87508780602 ops=31964562 p=12 *)
Lemma bsim_478_02 : halts (TM_from_str "1RB0RG_0LC1RA_---1LD_0LE1LE_1LF1RB_0RB1LG_1LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31964578). vm_cast_no_check (eq_refl (Some true)). Qed.

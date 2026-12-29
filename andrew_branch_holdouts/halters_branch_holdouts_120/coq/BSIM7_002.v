(* BSIM7_002.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902355588 ops=1507562 p=12 *)
Lemma bsim_002_00 : halts (TM_from_str "1RB1RD_0RC1RG_1RD0LA_1LE1RF_0LA0LE_0LG0RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125503987 ops=1507571 p=12 *)
Lemma bsim_002_01 : halts (TM_from_str "1RB0LE_1LC1RG_---0LD_0LE0LD_1RF1RB_0LB1RC_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124382901 ops=1507571 p=12 *)
Lemma bsim_002_02 : halts (TM_from_str "1RB0LE_1LC1RG_---0LD_0LE0LD_1RF1RB_0RA1RC_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

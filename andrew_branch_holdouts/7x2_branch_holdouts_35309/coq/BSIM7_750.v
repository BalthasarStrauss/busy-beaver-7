(* BSIM7_750.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124382915 ops=1507572 p=12 *)
Lemma bsim_750_00 : halts (TM_from_str "1RB0LD_1LC1RE_0LD0LC_1RE1RB_0RA0RF_1RG---_0LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507588). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124382905 ops=1507572 p=12 *)
Lemma bsim_750_01 : halts (TM_from_str "1RB0LD_1LC1RE_0LD0LC_1RE1RB_0RA0RF_1RG---_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507588). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125023523 ops=1507572 p=12 *)
Lemma bsim_750_02 : halts (TM_from_str "1RB0LF_1LC1RE_0LD0LC_1RE1RB_0RA0RF_1RG---_0LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507588). vm_cast_no_check (eq_refl (Some true)). Qed.

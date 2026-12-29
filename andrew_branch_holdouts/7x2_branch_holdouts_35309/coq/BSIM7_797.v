(* BSIM7_797.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=215468871207 ops=1538883 p=9 *)
Lemma bsim_797_00 : halts (TM_from_str "1RB1LF_0LC1LG_0RE1LD_1LE1RF_1RC0LA_1LB0RF_---1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 1538899). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184687375085 ops=1538883 p=9 *)
Lemma bsim_797_01 : halts (TM_from_str "1RB1LF_0LC1LG_0RE1LD_1LE1RF_1RF0LA_1LB0RF_---0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 1538899). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184687375087 ops=1538883 p=9 *)
Lemma bsim_797_02 : halts (TM_from_str "1RB1LF_0LC1LG_0RE1LD_1LE1RF_1RF0LA_1LB0RF_---1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 1538899). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_916.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33177060034 ops=22379077 p=12 *)
Lemma bsim_916_00 : halts (TM_from_str "1RB1LC_0RC0RA_0LD1RF_1LE1LC_1RF1LD_1RG0LB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49702058808 ops=22379501 p=12 *)
Lemma bsim_916_01 : halts (TM_from_str "1RB1LC_0LA1RE_0LD0LE_0RE1LF_1RB1RD_1LG0RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13107167390107 ops=22503477 p=12 *)
Lemma bsim_916_02 : halts (TM_from_str "1RB0RF_1LC0LB_1RD0LB_0RE1RC_1RA0LF_1LG---_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22503493). vm_cast_no_check (eq_refl (Some true)). Qed.

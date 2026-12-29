(* BSIM7_760.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184685132959 ops=1507574 p=12 *)
Lemma bsim_760_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA0RG_1LG0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92344328207 ops=1507574 p=12 *)
Lemma bsim_760_01 : halts (TM_from_str "1RB0LF_1LC1RG_0RE0LD_1LC0LD_---0LF_1RG0RC_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92344328207 ops=1507574 p=12 *)
Lemma bsim_760_02 : halts (TM_from_str "1RB0LF_1LC1RG_1LD0LC_0RE0LC_---0LF_1RG0RD_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

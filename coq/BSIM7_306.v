(* BSIM7_306.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110673183392056 ops=55190651 p=12 *)
Lemma bsim_306_00 : halts (TM_from_str "1RB1RE_0RC0LC_0RD0LA_0LE0LD_1RF1LD_0RG---_1LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55190667). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153233451581563 ops=60347908 p=12 *)
Lemma bsim_306_01 : halts (TM_from_str "1RB0LB_1LC1RB_0RF1RD_1RA0RE_1RC0LG_1RG---_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60347924). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=300240467290048 ops=63380164 p=12 *)
Lemma bsim_306_02 : halts (TM_from_str "1RB0RA_1LC0LF_1RF1LD_1LE---_0LC0LG_1LB0RG_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63380180). vm_cast_no_check (eq_refl (Some true)). Qed.

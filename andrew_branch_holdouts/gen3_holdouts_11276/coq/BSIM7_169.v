(* BSIM7_169.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61088232628 ops=744158 p=10 *)
Lemma bsim_169_00 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0RG_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744174). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088232599 ops=744158 p=10 *)
Lemma bsim_169_01 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1LG_0LG---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744174). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=61088232597 ops=744158 p=10 *)
Lemma bsim_169_02 : ~ halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1LG_0RF---") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 744174). vm_cast_no_check (eq_refl (Some false)). Qed.

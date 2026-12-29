(* BSIM7_352.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29465419683 ops=676905 p=12 *)
Lemma bsim_352_00 : halts (TM_from_str "1RB0LG_0RC0LC_1LD1RE_1RE0LF_1LB0RE_1RE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 676921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47143788446 ops=676905 p=12 *)
Lemma bsim_352_01 : halts (TM_from_str "1RB1RD_0RC0LC_1LD1RE_1RE0LF_1LB0RE_1RA0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 676921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29465419634 ops=676905 p=12 *)
Lemma bsim_352_02 : halts (TM_from_str "1RB1RD_0RC0LC_1LD1RE_1RE0LF_1LB0RE_1RE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 676921). vm_cast_no_check (eq_refl (Some true)). Qed.

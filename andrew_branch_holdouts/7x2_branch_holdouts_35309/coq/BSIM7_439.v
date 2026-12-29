(* BSIM7_439.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51527809044 ops=807212 p=12 *)
Lemma bsim_439_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0RE1LF_---1LA_0LA0LG_0LF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527809044 ops=807212 p=12 *)
Lemma bsim_439_01 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0RE1LF_---1LA_0LA0LG_0LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501618 ops=807212 p=12 *)
Lemma bsim_439_02 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LA0LF_0LE0LG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

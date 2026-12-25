(* BSIM7_371.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=550060723790437 ops=80118111 p=12 *)
Lemma bsim_371_00 : halts (TM_from_str "1RB0RG_1RC0RC_1RD1RB_1RE0RA_1LF---_1LA1LF_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 80118127). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=767312760330777 ops=81246225 p=12 *)
Lemma bsim_371_01 : halts (TM_from_str "1RB0RD_1RC0LC_0RD1RG_0RE1RA_1LF1RD_1LG---_0LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 81246241). vm_cast_no_check (eq_refl (Some true)). Qed.

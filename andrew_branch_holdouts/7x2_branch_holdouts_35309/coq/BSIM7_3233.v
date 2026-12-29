(* BSIM7_3233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586203717070 ops=28661172 p=12 *)
Lemma bsim_3233_00 : halts (TM_from_str "1RB0LE_0LC1RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661188). vm_cast_no_check (eq_refl (Some true)). Qed.

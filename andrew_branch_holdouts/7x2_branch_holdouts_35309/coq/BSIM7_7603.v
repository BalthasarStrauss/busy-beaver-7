(* BSIM7_7603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12083866811053171 ops=396015794 p=12 *)
Lemma bsim_7603_00 : halts (TM_from_str "1RB1RG_1LC1RB_1LB0RD_1RA1RE_1LF1RC_0LD0LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 396015810). vm_cast_no_check (eq_refl (Some true)). Qed.

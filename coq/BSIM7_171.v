(* BSIM7_171.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111748852078692 ops=69840463 p=12 *)
Lemma bsim_171_00 : halts (TM_from_str "1RB1LB_1LC---_1LE1LD_0RE1RE_1RG0LF_0LC0RD_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69840479). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125664961138 ops=89562376 p=12 *)
Lemma bsim_171_01 : halts (TM_from_str "1RB1LB_1RC0LD_1RD1LG_1RE0RA_0LF0LA_0LC1LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 89562392). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_2953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32576996357459 ops=23999538 p=12 *)
Lemma bsim_2953_00 : halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0RB0RG_0RF1RD_1RB1LF_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23999554). vm_cast_no_check (eq_refl (Some true)). Qed.

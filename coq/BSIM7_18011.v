(* BSIM7_18011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16492998426499 ops=20271897 p=12 *)
Lemma bsim_18011_00 : halts (TM_from_str "1RB0RG_1LC1RE_1RA0LD_1RE1LF_0RC---_1RG0LF_0LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20271913). vm_cast_no_check (eq_refl (Some true)). Qed.

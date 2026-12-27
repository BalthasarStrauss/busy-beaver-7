(* BSIM7_7251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50535630210490 ops=24506564 p=12 *)
Lemma bsim_7251_00 : halts (TM_from_str "1RB1RA_0LC1RG_0LF1LD_0LE1LB_0RB0LC_1LA---_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24506580). vm_cast_no_check (eq_refl (Some true)). Qed.

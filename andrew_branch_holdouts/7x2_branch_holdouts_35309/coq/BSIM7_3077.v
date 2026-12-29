(* BSIM7_3077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36149512672 ops=26166416 p=12 *)
Lemma bsim_3077_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0RD_1RE1LD_0RF1LF_---0RG_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

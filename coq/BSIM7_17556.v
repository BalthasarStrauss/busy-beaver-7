(* BSIM7_17556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59898028748836 ops=23006123 p=12 *)
Lemma bsim_17556_00 : halts (TM_from_str "1RB---_1LC0LF_1LD0LB_1RE1LF_1RB0RE_1LG0RC_0RG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23006139). vm_cast_no_check (eq_refl (Some true)). Qed.

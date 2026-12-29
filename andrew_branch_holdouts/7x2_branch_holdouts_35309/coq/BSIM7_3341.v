(* BSIM7_3341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56682454688893 ops=29710845 p=12 *)
Lemma bsim_3341_00 : halts (TM_from_str "1RB0RC_0LC1RE_1LF1LD_1RE1LF_0RC0RE_0LA0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29710861). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_9455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234931898005357 ops=42483769 p=12 *)
Lemma bsim_9455_00 : halts (TM_from_str "1RB0LF_1LC1LF_1LD0LB_1RE0LA_0RA0RE_0RC1LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42483785). vm_cast_no_check (eq_refl (Some true)). Qed.

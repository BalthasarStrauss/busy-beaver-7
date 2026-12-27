(* BSIM7_2271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85632718986 ops=31813153 p=10 *)
Lemma bsim_2271_00 : halts (TM_from_str "1RB0RD_0RC0LD_1LD1RE_1LB0LF_0RA0RD_1RA1LG_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31813169). vm_cast_no_check (eq_refl (Some true)). Qed.

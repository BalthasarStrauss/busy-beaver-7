(* BSIM7_17148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103012661585 ops=23777826 p=12 *)
Lemma bsim_17148_00 : halts (TM_from_str "1RB1LD_1RC1LB_0LA1RD_1LF0RE_1LA1LC_1RG0RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23777842). vm_cast_no_check (eq_refl (Some true)). Qed.

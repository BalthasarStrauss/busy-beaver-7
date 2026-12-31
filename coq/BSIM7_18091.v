(* BSIM7_18091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25301349686201 ops=20898234 p=9 *)
Lemma bsim_18091_00 : halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_1RA0RE_0RF0RC_1LD1RG_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20898250). vm_cast_no_check (eq_refl (Some true)). Qed.

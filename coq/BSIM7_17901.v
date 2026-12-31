(* BSIM7_17901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176983624 ops=21075677 p=12 *)
Lemma bsim_17901_00 : halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_0LB0LF_1RE0RB_1LG0LE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.

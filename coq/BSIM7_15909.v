(* BSIM7_15909.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29404270334202 ops=27671040 p=12 *)
Lemma bsim_15909_00 : halts (TM_from_str "1RB1LD_1RC0LD_0LD0RC_1RB1LE_0LF1LA_1LC1LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27671056). vm_cast_no_check (eq_refl (Some true)). Qed.

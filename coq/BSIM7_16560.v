(* BSIM7_16560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745838296 ops=21075677 p=12 *)
Lemma bsim_16560_00 : halts (TM_from_str "1RB1LD_0LC1LE_1LA1RC_0LC0LE_1LG0LF_1RF0RC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.

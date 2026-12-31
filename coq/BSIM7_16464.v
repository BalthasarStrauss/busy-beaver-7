(* BSIM7_16464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745838294 ops=21075677 p=12 *)
Lemma bsim_16464_00 : halts (TM_from_str "1RB1LE_1LC1RB_1RA1LD_0LB0LE_1LG0LF_1RF0RB_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.

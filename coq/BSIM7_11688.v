(* BSIM7_11688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186783456 ops=21075677 p=12 *)
Lemma bsim_11688_00 : halts (TM_from_str "1RB0LC_1LC1RB_0LE1LD_0LB1LF_1RE0RB_1LG0RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_14008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89950094145805 ops=23380016 p=12 *)
Lemma bsim_14008_00 : halts (TM_from_str "1RB0RE_1LC0LD_1RD1LB_0LF0RA_---0LB_0LG0LD_1RG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23380032). vm_cast_no_check (eq_refl (Some true)). Qed.

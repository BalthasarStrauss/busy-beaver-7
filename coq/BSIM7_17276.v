(* BSIM7_17276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668402528938 ops=24227658 p=12 *)
Lemma bsim_17276_00 : halts (TM_from_str "1RB0RB_1LC1RA_1LG0RD_1LB1RE_1LF0RG_---0LD_1RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24227674). vm_cast_no_check (eq_refl (Some true)). Qed.

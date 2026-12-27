(* BSIM7_8796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105161212737 ops=40539972 p=12 *)
Lemma bsim_8796_00 : halts (TM_from_str "1RB1RD_1LC1RE_0LD1LC_1RA0LF_1RG1LD_1RD0RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40539988). vm_cast_no_check (eq_refl (Some true)). Qed.

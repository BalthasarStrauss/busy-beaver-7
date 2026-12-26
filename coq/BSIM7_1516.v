(* BSIM7_1516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42052322119444 ops=24487917 p=12 *)
Lemma bsim_1516_00 : halts (TM_from_str "1RB0RB_1LC1RA_0LF0LD_1RE1LG_1RE1LB_---1RB_1LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24487933). vm_cast_no_check (eq_refl (Some true)). Qed.

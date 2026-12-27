(* BSIM7_9560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=484884811360105 ops=42664125 p=10 *)
Lemma bsim_9560_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LE1LB_0RF1RB_0RA0LF_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42664141). vm_cast_no_check (eq_refl (Some true)). Qed.

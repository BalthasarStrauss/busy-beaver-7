(* BSIM7_9398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112588495630920 ops=42235951 p=8 *)
Lemma bsim_9398_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RE1LD_0LC1RA_0LF0RA_---1LB_0RF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42235967). vm_cast_no_check (eq_refl (Some true)). Qed.

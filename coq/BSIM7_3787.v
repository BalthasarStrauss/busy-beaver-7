(* BSIM7_3787.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3787) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44746566599 ops=22201004 p=12 *)
Lemma bsim_3787_00 : halts (TM_from_str "1RB0RB_0LC1RG_---0RD_1LE0LG_1LF1RE_0LG0LD_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22201020). vm_cast_no_check (eq_refl (Some true)). Qed.

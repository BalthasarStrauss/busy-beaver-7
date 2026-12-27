(* BSIM7_9610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22914892875655 ops=24427439 p=12 *)
Lemma bsim_9610_00 : halts (TM_from_str "1RB---_0LC0RE_1RG0RD_1RE0RA_1LF1RA_0RG0LF_0LE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24427455). vm_cast_no_check (eq_refl (Some true)). Qed.

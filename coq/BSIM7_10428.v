(* BSIM7_10428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34940760027 ops=44518088 p=8 *)
Lemma bsim_10428_00 : halts (TM_from_str "1RB1RA_0LC1LA_0RG0LD_1LE1LD_1RF0LC_1RA0RC_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44518104). vm_cast_no_check (eq_refl (Some true)). Qed.

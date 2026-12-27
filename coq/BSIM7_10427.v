(* BSIM7_10427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34940862293 ops=44518088 p=8 *)
Lemma bsim_10427_00 : halts (TM_from_str "1RB1RA_0LC1LA_0RG0LD_1LE1LD_1RF0LC_1LA0RC_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44518104). vm_cast_no_check (eq_refl (Some true)). Qed.

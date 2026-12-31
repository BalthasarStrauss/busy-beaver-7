(* BSIM7_16541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41700374347873 ops=22244972 p=12 *)
Lemma bsim_16541_00 : halts (TM_from_str "1RB0LF_1RC0LB_0RD0RG_1LE1RF_1LB0RA_1RA0LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22244988). vm_cast_no_check (eq_refl (Some true)). Qed.

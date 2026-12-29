(* BSIM7_4913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=659396836747022 ops=68567784 p=12 *)
Lemma bsim_4913_00 : halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_1LE0RG_1RF0RA_0LE0RF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68567800). vm_cast_no_check (eq_refl (Some true)). Qed.

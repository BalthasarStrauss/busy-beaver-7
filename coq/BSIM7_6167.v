(* BSIM7_6167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18294543564732 ops=31547794 p=12 *)
Lemma bsim_6167_00 : halts (TM_from_str "1RB0LG_0LC1LG_1LD1LC_0LE1LB_1RF0RF_1RA1RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31547810). vm_cast_no_check (eq_refl (Some true)). Qed.

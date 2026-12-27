(* BSIM7_8427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208630283420168 ops=39744426 p=12 *)
Lemma bsim_8427_00 : halts (TM_from_str "1RB1RC_1LB0RA_1RD1RF_1LE1RA_1RF0LE_0RG---_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39744442). vm_cast_no_check (eq_refl (Some true)). Qed.

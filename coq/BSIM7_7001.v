(* BSIM7_7001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42468588453159 ops=29868006 p=8 *)
Lemma bsim_7001_00 : halts (TM_from_str "1RB---_1RC0RC_1RD1RF_1LE0LG_1LB0LE_1LD0RA_0LG1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29868022). vm_cast_no_check (eq_refl (Some true)). Qed.

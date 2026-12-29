(* BSIM7_370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=407222936793 ops=2744587 p=12 *)
Lemma bsim_370_00 : halts (TM_from_str "1RB0LD_0RC0RG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2744603). vm_cast_no_check (eq_refl (Some true)). Qed.

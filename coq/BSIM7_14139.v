(* BSIM7_14139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42597527126 ops=20955634 p=12 *)
Lemma bsim_14139_00 : halts (TM_from_str "1RB1RD_1LC1LG_---1RA_1LE0RF_1LB0LA_1LB1RF_1LG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20955650). vm_cast_no_check (eq_refl (Some true)). Qed.

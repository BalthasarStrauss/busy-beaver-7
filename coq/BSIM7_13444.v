(* BSIM7_13444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110317410714325 ops=38832986 p=12 *)
Lemma bsim_13444_00 : halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_0LA1RF_0LD1LE_0LE1RB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38833002). vm_cast_no_check (eq_refl (Some true)). Qed.

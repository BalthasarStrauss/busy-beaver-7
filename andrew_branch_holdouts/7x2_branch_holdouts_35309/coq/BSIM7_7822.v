(* BSIM7_7822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26154197401671484 ops=484549631 p=12 *)
Lemma bsim_7822_00 : halts (TM_from_str "1RB---_1RC0RG_1LD0RF_0LA0LE_1LB0LE_0RD1RA_1RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 484549647). vm_cast_no_check (eq_refl (Some true)). Qed.

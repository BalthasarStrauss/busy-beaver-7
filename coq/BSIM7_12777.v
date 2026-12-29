(* BSIM7_12777.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12777) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120008693512059 ops=21533452 p=12 *)
Lemma bsim_12777_00 : halts (TM_from_str "1RB0RG_0RC---_1RD0RF_1LE1RF_0LA0LD_0RE0RG_1LF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21533468). vm_cast_no_check (eq_refl (Some true)). Qed.

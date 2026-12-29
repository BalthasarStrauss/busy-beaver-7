(* BSIM7_1709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=781862615799 ops=4406254 p=12 *)
Lemma bsim_1709_00 : halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA---_1LA1LE_1RF0RA_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4406270). vm_cast_no_check (eq_refl (Some true)). Qed.

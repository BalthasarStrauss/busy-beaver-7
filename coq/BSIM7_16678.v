(* BSIM7_16678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228909137984 ops=20786869 p=9 *)
Lemma bsim_16678_00 : halts (TM_from_str "1RB1RF_1RC1LE_1LD0RG_1LA0LD_0RF0LF_0RB0LD_0RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20786885). vm_cast_no_check (eq_refl (Some true)). Qed.

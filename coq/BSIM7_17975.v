(* BSIM7_17975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228909137988 ops=20786869 p=9 *)
Lemma bsim_17975_00 : halts (TM_from_str "1RB1RF_1RC1LF_1LD0RG_0RB0LE_1LA1RA_0RD0LD_0RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20786885). vm_cast_no_check (eq_refl (Some true)). Qed.

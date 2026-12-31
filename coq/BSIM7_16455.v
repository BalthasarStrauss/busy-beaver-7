(* BSIM7_16455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79174847183972 ops=20731476 p=12 *)
Lemma bsim_16455_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LA1LD_1LD0RA_0RA1RG_0RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20731492). vm_cast_no_check (eq_refl (Some true)). Qed.

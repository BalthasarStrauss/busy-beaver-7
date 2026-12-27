(* BSIM7_3745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145642173171 ops=30695605 p=12 *)
Lemma bsim_3745_00 : halts (TM_from_str "1RB0LD_0RC1LE_1RD1RG_1LA0LD_---0RF_0RB1RA_1LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30695621). vm_cast_no_check (eq_refl (Some true)). Qed.

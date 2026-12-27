(* BSIM7_4321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98233029635 ops=26834825 p=12 *)
Lemma bsim_4321_00 : halts (TM_from_str "1RB1RD_1LC1LE_0LD1LC_1RA1LG_---1RF_0RE0LA_1RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26834841). vm_cast_no_check (eq_refl (Some true)). Qed.

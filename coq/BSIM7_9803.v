(* BSIM7_9803.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186037053694001 ops=42984609 p=12 *)
Lemma bsim_9803_00 : halts (TM_from_str "1RB1LF_1RC1RG_0RD0RA_1LE1RA_0LA0LE_---0LE_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42984625). vm_cast_no_check (eq_refl (Some true)). Qed.

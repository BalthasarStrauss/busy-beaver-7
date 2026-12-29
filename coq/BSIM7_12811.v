(* BSIM7_12811.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155689136904154 ops=25003223 p=12 *)
Lemma bsim_12811_00 : halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA0RA_1LD1RE_0RA1RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25003239). vm_cast_no_check (eq_refl (Some true)). Qed.

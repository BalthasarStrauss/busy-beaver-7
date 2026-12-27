(* BSIM7_4917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35197333845329 ops=26401367 p=12 *)
Lemma bsim_4917_00 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RA_1LE0RF_0LA0LE_0RD0RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26401383). vm_cast_no_check (eq_refl (Some true)). Qed.

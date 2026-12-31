(* BSIM7_17086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34958740241256 ops=23411686 p=12 *)
Lemma bsim_17086_00 : halts (TM_from_str "1RB1LE_0RC0RF_1RD0RE_1LA1RF_0LA0LE_1RC0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23411702). vm_cast_no_check (eq_refl (Some true)). Qed.

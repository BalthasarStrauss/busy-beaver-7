(* BSIM7_4086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127878364810551 ops=43318445 p=12 *)
Lemma bsim_4086_00 : halts (TM_from_str "1RB0LA_0RC---_0LD1LE_1LA0RF_1RD0LC_1RE0RG_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43318461). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_10280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130388917597014 ops=43896955 p=12 *)
Lemma bsim_10280_00 : halts (TM_from_str "1RB1LD_0LC0LE_1LE0RD_1LB---_1RF0LA_1RG0RF_0LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43896971). vm_cast_no_check (eq_refl (Some true)). Qed.

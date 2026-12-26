(* BSIM7_1636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11267288361206 ops=21554366 p=10 *)
Lemma bsim_1636_00 : halts (TM_from_str "1RB0RC_1LC1RF_1LD1LB_1RE1LE_0LG0RB_1RD0RD_---1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21554382). vm_cast_no_check (eq_refl (Some true)). Qed.

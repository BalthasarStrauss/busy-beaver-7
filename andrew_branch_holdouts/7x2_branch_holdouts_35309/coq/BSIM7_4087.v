(* BSIM7_4087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127878364810549 ops=43318445 p=12 *)
Lemma bsim_4087_00 : halts (TM_from_str "1RB0LE_1LC0RF_1RD0LC_0RE---_0LB1LA_1RA0RG_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43318461). vm_cast_no_check (eq_refl (Some true)). Qed.

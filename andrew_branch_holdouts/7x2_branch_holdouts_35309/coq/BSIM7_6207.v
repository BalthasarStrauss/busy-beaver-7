(* BSIM7_6207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123182553412843 ops=101671659 p=12 *)
Lemma bsim_6207_00 : halts (TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RG---_0RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 101671675). vm_cast_no_check (eq_refl (Some true)). Qed.

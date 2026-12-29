(* BSIM7_12597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737681296092 ops=40894571 p=8 *)
Lemma bsim_12597_00 : halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0RE1LE_1LB---_1RB0RG_0RD1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40894587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_5254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5573602364540 ops=28401287 p=12 *)
Lemma bsim_5254_00 : halts (TM_from_str "1RB0RF_0RC1RC_1LD1RF_0LE0LD_1LB1LD_1RA0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28401303). vm_cast_no_check (eq_refl (Some true)). Qed.

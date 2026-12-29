(* BSIM7_6061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50868568441 ops=89198885 p=4 *)
Lemma bsim_6061_00 : halts (TM_from_str "1RB0RD_1LC---_1RA1LC_1RF1LE_0LD0LG_0RA0RF_1LB1RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 89198901). vm_cast_no_check (eq_refl (Some true)). Qed.

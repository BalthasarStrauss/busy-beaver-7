(* BSIM7_5207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5250246131647 ops=22101095 p=8 *)
Lemma bsim_5207_00 : halts (TM_from_str "1RB1LB_1RC0LC_0RD0LD_1LE1RF_0LB0LE_0RA0RG_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22101111). vm_cast_no_check (eq_refl (Some true)). Qed.

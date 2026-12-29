(* BSIM7_13977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23313312938250 ops=22671222 p=12 *)
Lemma bsim_13977_00 : halts (TM_from_str "1RB---_1LC0LF_1RF1LD_1LE0LA_0RB1LE_1LB0RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22671238). vm_cast_no_check (eq_refl (Some true)). Qed.

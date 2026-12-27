(* BSIM7_4446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154779219624597 ops=26525725 p=7 *)
Lemma bsim_4446_00 : halts (TM_from_str "1RB1RG_1LC0RB_1RF1LD_0LE---_0LF1LE_1LC0RA_1LE1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26525741). vm_cast_no_check (eq_refl (Some true)). Qed.

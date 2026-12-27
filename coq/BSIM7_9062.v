(* BSIM7_9062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14974412561986 ops=20798595 p=12 *)
Lemma bsim_9062_00 : halts (TM_from_str "1RB1LE_1RC1LE_1LD0RF_1LB0LE_0LD0RE_1RA0RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20798611). vm_cast_no_check (eq_refl (Some true)). Qed.

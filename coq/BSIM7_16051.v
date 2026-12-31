(* BSIM7_16051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30684948859728 ops=21092668 p=12 *)
Lemma bsim_16051_00 : halts (TM_from_str "1RB0LD_1RC0RC_1LA0RB_1LF1LE_1LD---_1LG0LB_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21092684). vm_cast_no_check (eq_refl (Some true)). Qed.

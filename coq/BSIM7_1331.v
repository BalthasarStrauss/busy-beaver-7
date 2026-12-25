(* BSIM7_1331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8702604696352 ops=20909965 p=8 *)
Lemma bsim_1331_00 : halts (TM_from_str "1RB0LG_1LC1LD_0LF1RD_0RC1LE_---1RC_1LG0RB_1RC1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20909981). vm_cast_no_check (eq_refl (Some true)). Qed.

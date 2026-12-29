(* BSIM7_12252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26091527255414 ops=21315946 p=7 *)
Lemma bsim_12252_00 : halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_1LE---_0LF1LE_0LG0RA_1LB1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21315962). vm_cast_no_check (eq_refl (Some true)). Qed.

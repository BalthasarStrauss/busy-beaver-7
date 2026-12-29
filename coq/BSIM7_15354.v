(* BSIM7_15354.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72202224202 ops=26417973 p=12 *)
Lemma bsim_15354_00 : halts (TM_from_str "1RB0LB_1LC1LE_1RG1RD_---1RE_0RF0LB_1LF0LA_0LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26417989). vm_cast_no_check (eq_refl (Some true)). Qed.

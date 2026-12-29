(* BSIM7_11933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5217333790367 ops=20462777 p=12 *)
Lemma bsim_11933_00 : halts (TM_from_str "1RB1LC_1LC0RD_1LA0LB_1RB1RE_1RF0RG_---1LE_1RC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.

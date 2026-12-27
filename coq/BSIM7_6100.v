(* BSIM7_6100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143248155401 ops=22439277 p=8 *)
Lemma bsim_6100_00 : halts (TM_from_str "1RB0LE_0LC0RG_0RD1LB_0LE0RF_1LF---_1LA0LB_1LG1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22439293). vm_cast_no_check (eq_refl (Some true)). Qed.

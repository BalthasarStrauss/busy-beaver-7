(* BSIM7_3280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153697068476310 ops=35073021 p=12 *)
Lemma bsim_3280_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LF0RD_1LC1LE_0LD---_0LG1LD_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073037). vm_cast_no_check (eq_refl (Some true)). Qed.

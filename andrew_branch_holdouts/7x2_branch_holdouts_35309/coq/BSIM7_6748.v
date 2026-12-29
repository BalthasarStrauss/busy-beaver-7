(* BSIM7_6748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10337277652 ops=195182340 p=12 *)
Lemma bsim_6748_00 : halts (TM_from_str "1RB0RG_0RC0RD_1LD0LB_0LE1LE_1RF0LD_0RB0RA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 195182356). vm_cast_no_check (eq_refl (Some true)). Qed.

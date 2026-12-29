(* BSIM7_3150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22093806730 ops=26196026 p=10 *)
Lemma bsim_3150_00 : halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_0RG1LF_1LE0LB_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26196042). vm_cast_no_check (eq_refl (Some true)). Qed.

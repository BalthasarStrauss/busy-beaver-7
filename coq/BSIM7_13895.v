(* BSIM7_13895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127245800951635 ops=22525596 p=12 *)
Lemma bsim_13895_00 : halts (TM_from_str "1RB1LA_1LA1LC_---1LD_0LE1LF_0RF1LE_1RG0LB_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.

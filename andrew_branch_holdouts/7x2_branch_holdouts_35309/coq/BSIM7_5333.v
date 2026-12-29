(* BSIM7_5333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148180944540 ops=87855103 p=10 *)
Lemma bsim_5333_00 : halts (TM_from_str "1RB0RD_1LC1RB_0LE1LA_---0LE_1RF0LF_1RG1LF_0LA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855119). vm_cast_no_check (eq_refl (Some true)). Qed.

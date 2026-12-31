(* BSIM7_18545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10885766641834 ops=23233312 p=12 *)
Lemma bsim_18545_00 : halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_1LF---_0LG1LD_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23233328). vm_cast_no_check (eq_refl (Some true)). Qed.

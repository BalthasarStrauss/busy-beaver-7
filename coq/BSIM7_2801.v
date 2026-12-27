(* BSIM7_2801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216157048833017 ops=35114696 p=12 *)
Lemma bsim_2801_00 : halts (TM_from_str "1RB---_1LC1LB_1RD0LD_0LE1RF_1RF1LG_1LB0RE_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35114712). vm_cast_no_check (eq_refl (Some true)). Qed.

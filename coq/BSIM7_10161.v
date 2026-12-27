(* BSIM7_10161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143110228974565 ops=35113422 p=12 *)
Lemma bsim_10161_00 : halts (TM_from_str "1RB0LD_1LC1LG_0LA0LD_1LE0LF_1LF0LB_0RB0RF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35113438). vm_cast_no_check (eq_refl (Some true)). Qed.

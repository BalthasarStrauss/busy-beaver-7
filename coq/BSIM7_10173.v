(* BSIM7_10173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146608617529569 ops=37144784 p=12 *)
Lemma bsim_10173_00 : halts (TM_from_str "1RB1LE_0RC1RA_1RD0LA_1LA0LG_0LF0RB_0LD1LF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37144800). vm_cast_no_check (eq_refl (Some true)). Qed.

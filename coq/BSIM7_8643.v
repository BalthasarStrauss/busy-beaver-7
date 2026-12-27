(* BSIM7_8643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125801931016 ops=37346891 p=12 *)
Lemma bsim_8643_00 : halts (TM_from_str "1RB1LG_0LC1RB_---1RD_0RE0LB_1LF1RD_1LA1LE_0LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37346907). vm_cast_no_check (eq_refl (Some true)). Qed.

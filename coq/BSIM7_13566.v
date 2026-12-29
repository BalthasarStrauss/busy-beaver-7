(* BSIM7_13566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29145315250 ops=21092631 p=12 *)
Lemma bsim_13566_00 : halts (TM_from_str "1RB0LB_1RC1RF_0RD1RG_1LE1RD_0LF0LA_1LA0LB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21092647). vm_cast_no_check (eq_refl (Some true)). Qed.

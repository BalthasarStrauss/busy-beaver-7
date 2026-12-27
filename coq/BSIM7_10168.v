(* BSIM7_10168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40844514430016 ops=36594411 p=8 *)
Lemma bsim_10168_00 : halts (TM_from_str "1RB0LA_1LC1RD_1LB1LA_0LF0RE_0RB1RF_---0RG_1RA1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36594427). vm_cast_no_check (eq_refl (Some true)). Qed.

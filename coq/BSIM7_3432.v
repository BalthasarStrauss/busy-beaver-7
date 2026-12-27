(* BSIM7_3432.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3432) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821398375039 ops=39125534 p=8 *)
Lemma bsim_3432_00 : halts (TM_from_str "1RB1LG_0LC1RD_---0RD_1LE1RD_0LF1RF_1LA0RD_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.

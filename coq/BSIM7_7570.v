(* BSIM7_7570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42818743943 ops=24823195 p=10 *)
Lemma bsim_7570_00 : halts (TM_from_str "1RB1LF_1LC1LB_1RD0LD_1LA0LE_---1RC_1LA0RG_0RA1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24823211). vm_cast_no_check (eq_refl (Some true)). Qed.

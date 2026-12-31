(* BSIM7_18739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47907266604321 ops=24559215 p=8 *)
Lemma bsim_18739_00 : halts (TM_from_str "1RB---_0LC1LB_1LF1RD_0LD1LE_1RC0RE_1RE1LG_0LB1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24559231). vm_cast_no_check (eq_refl (Some true)). Qed.

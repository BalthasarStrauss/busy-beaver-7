(* BSIM7_1971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120525692226 ops=28368284 p=12 *)
Lemma bsim_1971_00 : halts (TM_from_str "1RB1LA_1LC0RD_1LA0LB_1RE1RC_1LF0LA_0LG1LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28368300). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_4789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301652668350 ops=25172760 p=12 *)
Lemma bsim_4789_00 : halts (TM_from_str "1RB1LF_1LC0RA_1RF0RD_1LA0LE_1LB0LA_0RB1LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

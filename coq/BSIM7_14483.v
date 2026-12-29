(* BSIM7_14483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301652668349 ops=25172760 p=12 *)
Lemma bsim_14483_00 : halts (TM_from_str "1RB1LG_1LC0RA_0RF0RD_1LA0LE_1LB0LA_0LD1LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

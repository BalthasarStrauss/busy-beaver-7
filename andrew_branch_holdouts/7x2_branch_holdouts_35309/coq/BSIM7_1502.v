(* BSIM7_1502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=413451561364 ops=2763079 p=12 *)
Lemma bsim_1502_00 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2763095). vm_cast_no_check (eq_refl (Some true)). Qed.

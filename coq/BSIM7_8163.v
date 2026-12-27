(* BSIM7_8163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17971081456 ops=37369369 p=6 *)
Lemma bsim_8163_00 : halts (TM_from_str "1RB1LF_1RC0LE_0RD0RA_1LD0RB_1RF1LG_0LA1LB_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37369385). vm_cast_no_check (eq_refl (Some true)). Qed.

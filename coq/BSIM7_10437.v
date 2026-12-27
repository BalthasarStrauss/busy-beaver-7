(* BSIM7_10437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25729726790 ops=44535219 p=9 *)
Lemma bsim_10437_00 : halts (TM_from_str "1RB1LE_0LC1LG_1LF0RD_0RE1LA_1RC0RF_1RD0LB_---0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 44535235). vm_cast_no_check (eq_refl (Some true)). Qed.

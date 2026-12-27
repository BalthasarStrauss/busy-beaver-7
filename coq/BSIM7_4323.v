(* BSIM7_4323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25872970443 ops=26974128 p=10 *)
Lemma bsim_4323_00 : halts (TM_from_str "1RB0LE_1RC1LC_0RD0LF_0RE1RD_1LA0LB_0LA1LG_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26974144). vm_cast_no_check (eq_refl (Some true)). Qed.

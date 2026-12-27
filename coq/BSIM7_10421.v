(* BSIM7_10421.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130310165856305 ops=44505032 p=12 *)
Lemma bsim_10421_00 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE0RD_1RB0RF_0LA1LC_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44505048). vm_cast_no_check (eq_refl (Some true)). Qed.

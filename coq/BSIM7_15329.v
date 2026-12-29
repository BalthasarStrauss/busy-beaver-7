(* BSIM7_15329.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1292008753597 ops=24385825 p=10 *)
Lemma bsim_15329_00 : halts (TM_from_str "1RB1LC_1RC1RB_1RD1LA_1RE0RF_1LA---_0RA0LG_1LF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24385841). vm_cast_no_check (eq_refl (Some true)). Qed.

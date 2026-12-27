(* BSIM7_5560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1292008764769 ops=24385825 p=10 *)
Lemma bsim_5560_00 : halts (TM_from_str "1RB1LC_1RC1RB_1RD1LA_0RE0RF_1LB---_0RA0LG_1LF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24385841). vm_cast_no_check (eq_refl (Some true)). Qed.

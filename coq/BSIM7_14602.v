(* BSIM7_14602.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53623459319 ops=24408445 p=12 *)
Lemma bsim_14602_00 : halts (TM_from_str "1RB1LD_1RC1LE_1LA1RB_0LA0LB_0RG1RF_0RE0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24408461). vm_cast_no_check (eq_refl (Some true)). Qed.

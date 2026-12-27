(* BSIM7_5510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56284843648009 ops=35306662 p=12 *)
Lemma bsim_5510_00 : halts (TM_from_str "1RB1LA_0LA1RC_0RD1LE_0LA1RB_1LG0LF_0LA1LC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35306678). vm_cast_no_check (eq_refl (Some true)). Qed.

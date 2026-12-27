(* BSIM7_6429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54130639589 ops=26148472 p=12 *)
Lemma bsim_6429_00 : halts (TM_from_str "1RB0RF_1LC0RD_1RE1LA_---0RC_1RF1RC_0LG0LB_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26148488). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_13306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51336546336442 ops=21647196 p=4 *)
Lemma bsim_13306_00 : halts (TM_from_str "1RB0LD_1LC1RF_1RA1LD_1RE1LA_0LB0LA_0RC0RG_---1RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 21647212). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_5447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168213275816 ops=32743266 p=12 *)
Lemma bsim_5447_00 : halts (TM_from_str "1RB1LA_1RC1LB_0RD0LG_1RE0LA_1RF0RB_1LD---_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743282). vm_cast_no_check (eq_refl (Some true)). Qed.

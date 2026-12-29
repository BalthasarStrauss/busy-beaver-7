(* BSIM7_2988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136550540 ops=26166416 p=12 *)
Lemma bsim_2988_00 : halts (TM_from_str "1RB---_1RC1RF_1LD0RD_1RE1LD_0LA1RF_1RB0LG_0RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

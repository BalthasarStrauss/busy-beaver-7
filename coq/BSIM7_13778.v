(* BSIM7_13778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18733155613 ops=20556118 p=8 *)
Lemma bsim_13778_00 : halts (TM_from_str "1RB1RF_1RC0RC_0RD0RC_1RE1LA_0LA1RA_1LG---_0LE0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20556134). vm_cast_no_check (eq_refl (Some true)). Qed.

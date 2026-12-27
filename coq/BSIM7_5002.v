(* BSIM7_5002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35191317627455 ops=24602450 p=12 *)
Lemma bsim_5002_00 : halts (TM_from_str "1RB0LA_0LB0LC_1LA1RD_1RE1RB_0RF1RG_1RC0RF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24602466). vm_cast_no_check (eq_refl (Some true)). Qed.

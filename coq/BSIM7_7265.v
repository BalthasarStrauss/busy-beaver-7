(* BSIM7_7265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43951381460112 ops=26407703 p=12 *)
Lemma bsim_7265_00 : halts (TM_from_str "1RB1LC_0LA0RF_1LD0LB_0LE1LG_1LA0RG_1RB0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26407719). vm_cast_no_check (eq_refl (Some true)). Qed.

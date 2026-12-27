(* BSIM7_5508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103030422590722 ops=35261526 p=12 *)
Lemma bsim_5508_00 : halts (TM_from_str "1RB0LA_1LC1RD_0RE1LA_1RA0RC_0LD0RF_---1RG_1RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35261542). vm_cast_no_check (eq_refl (Some true)). Qed.

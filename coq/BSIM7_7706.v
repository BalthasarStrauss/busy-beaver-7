(* BSIM7_7706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7290739476535 ops=28583021 p=12 *)
Lemma bsim_7706_00 : halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LG_0RF0LD_1RC---_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28583037). vm_cast_no_check (eq_refl (Some true)). Qed.

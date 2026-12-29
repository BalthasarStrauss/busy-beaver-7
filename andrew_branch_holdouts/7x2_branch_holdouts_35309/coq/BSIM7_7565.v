(* BSIM7_7565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055911644352678 ops=385773980 p=12 *)
Lemma bsim_7565_00 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_0RE0LG_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773996). vm_cast_no_check (eq_refl (Some true)). Qed.

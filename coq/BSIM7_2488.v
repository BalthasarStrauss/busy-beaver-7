(* BSIM7_2488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83656199404560 ops=34342108 p=7 *)
Lemma bsim_2488_00 : halts (TM_from_str "1RB---_1LC0RG_0LE1LD_0LE1RF_0RF0RC_1RB0LF_0RD1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

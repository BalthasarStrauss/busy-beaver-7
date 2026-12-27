(* BSIM7_5812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37205327157976 ops=30807660 p=12 *)
Lemma bsim_5812_00 : halts (TM_from_str "1RB---_0RC0RD_1LD1RA_0LE0LF_1RG1LF_0LG0LD_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30807676). vm_cast_no_check (eq_refl (Some true)). Qed.

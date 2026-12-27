(* BSIM7_11036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84844585958 ops=22957382 p=12 *)
Lemma bsim_11036_00 : halts (TM_from_str "1RB1RF_1LC1LG_---1LD_1LE1LF_1RD0LB_0LG0RA_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22957398). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_11928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39499094684 ops=20032865 p=12 *)
Lemma bsim_11928_00 : halts (TM_from_str "1RB0LF_0RC0RD_1LB1LA_1LE1RD_0LB1LC_1LG0LB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20032881). vm_cast_no_check (eq_refl (Some true)). Qed.

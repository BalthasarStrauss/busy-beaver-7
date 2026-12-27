(* BSIM7_4686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21337046170158 ops=28698949 p=12 *)
Lemma bsim_4686_00 : halts (TM_from_str "1RB0RB_1RC1RG_1RD0RA_1LE1LB_0RD1LF_0LD0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28698965). vm_cast_no_check (eq_refl (Some true)). Qed.

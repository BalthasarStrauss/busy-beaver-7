(* BSIM7_3559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65395056415986 ops=32946872 p=10 *)
Lemma bsim_3559_00 : halts (TM_from_str "1RB0RA_0LC0RC_1LD1LA_1LE---_1RA1LF_0LG0RG_0LE0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32946888). vm_cast_no_check (eq_refl (Some true)). Qed.

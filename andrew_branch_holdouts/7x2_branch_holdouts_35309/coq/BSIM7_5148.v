(* BSIM7_5148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30402405310 ops=82049323 p=4 *)
Lemma bsim_5148_00 : halts (TM_from_str "1RB1LG_0RC0RB_0RD0RA_1LE1RA_0LF---_1LG0RD_0LA0LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 82049339). vm_cast_no_check (eq_refl (Some true)). Qed.

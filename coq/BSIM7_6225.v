(* BSIM7_6225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106666279742622 ops=37840463 p=10 *)
Lemma bsim_6225_00 : halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LC0LE_1RA1LF_0LA0LG_0RF0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37840479). vm_cast_no_check (eq_refl (Some true)). Qed.

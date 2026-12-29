(* BSIM7_13459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78642665573644 ops=41977697 p=12 *)
Lemma bsim_13459_00 : halts (TM_from_str "1RB---_1LC0LE_1RE0RD_1LF1RC_1LD1RA_0LG0LF_0RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41977713). vm_cast_no_check (eq_refl (Some true)). Qed.

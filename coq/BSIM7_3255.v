(* BSIM7_3255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74414087469 ops=32307742 p=12 *)
Lemma bsim_3255_00 : halts (TM_from_str "1RB0RC_0RC1RA_1LD1RC_0LA1LE_1LG1LF_0LB0RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32307758). vm_cast_no_check (eq_refl (Some true)). Qed.

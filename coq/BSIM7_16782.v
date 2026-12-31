(* BSIM7_16782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25746135572818 ops=20368340 p=12 *)
Lemma bsim_16782_00 : halts (TM_from_str "1RB1RF_0RC0RB_0LD0RA_1RE---_0LF1LC_1RB1LG_0LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20368356). vm_cast_no_check (eq_refl (Some true)). Qed.

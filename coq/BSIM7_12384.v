(* BSIM7_12384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96502487091044 ops=37822728 p=12 *)
Lemma bsim_12384_00 : halts (TM_from_str "1RB0LB_0LC0LF_---0RD_1RE0LB_1LF1RA_1LG1LD_0LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_3873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117671305882905 ops=35243887 p=12 *)
Lemma bsim_3873_00 : halts (TM_from_str "1RB1RE_1RC0RG_1LD1RC_1LG0RA_1LF1RD_0LA0LF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243903). vm_cast_no_check (eq_refl (Some true)). Qed.

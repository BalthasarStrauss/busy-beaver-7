(* BSIM7_3870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84050962181183 ops=35243887 p=12 *)
Lemma bsim_3870_00 : halts (TM_from_str "1RB1RE_1LC0RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243903). vm_cast_no_check (eq_refl (Some true)). Qed.

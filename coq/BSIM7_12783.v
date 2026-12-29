(* BSIM7_12783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63992127617 ops=21817566 p=12 *)
Lemma bsim_12783_00 : halts (TM_from_str "1RB1LA_1LC0RC_1LD1RD_1LF0RE_1LE0LA_---0LG_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21817582). vm_cast_no_check (eq_refl (Some true)). Qed.

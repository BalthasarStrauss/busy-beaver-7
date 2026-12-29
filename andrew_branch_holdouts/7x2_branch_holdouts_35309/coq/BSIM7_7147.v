(* BSIM7_7147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19352977479 ops=264744031 p=12 *)
Lemma bsim_7147_00 : halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RB0RE_1LF0RC_1LF1LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264744047). vm_cast_no_check (eq_refl (Some true)). Qed.

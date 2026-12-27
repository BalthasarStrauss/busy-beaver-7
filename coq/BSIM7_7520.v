(* BSIM7_7520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22568805177 ops=23480498 p=12 *)
Lemma bsim_7520_00 : halts (TM_from_str "1RB0RC_1RC1RA_1RD0LC_1RE0RE_1LF0RA_1LC1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23480514). vm_cast_no_check (eq_refl (Some true)). Qed.

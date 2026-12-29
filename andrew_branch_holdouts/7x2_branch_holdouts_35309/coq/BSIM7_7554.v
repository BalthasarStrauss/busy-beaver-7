(* BSIM7_7554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069888510776261 ops=385773978 p=12 *)
Lemma bsim_7554_00 : halts (TM_from_str "1RB1RE_1RC1RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773994). vm_cast_no_check (eq_refl (Some true)). Qed.

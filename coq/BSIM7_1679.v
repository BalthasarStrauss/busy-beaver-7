(* BSIM7_1679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907574908329 ops=25096221 p=4 *)
Lemma bsim_1679_00 : halts (TM_from_str "1RB0RE_0LB1RC_1LD---_1RF0LE_1RD1LG_1RA0LG_1RF1LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25096237). vm_cast_no_check (eq_refl (Some true)). Qed.

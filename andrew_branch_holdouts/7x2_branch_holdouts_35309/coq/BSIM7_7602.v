(* BSIM7_7602.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069889289153783 ops=396015794 p=12 *)
Lemma bsim_7602_00 : halts (TM_from_str "1RB1RG_1LC0LE_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 396015810). vm_cast_no_check (eq_refl (Some true)). Qed.

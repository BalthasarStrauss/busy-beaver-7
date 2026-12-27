(* BSIM7_8095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37064544360212 ops=35311223 p=12 *)
Lemma bsim_8095_00 : halts (TM_from_str "1RB1LG_1RC1RG_1LD0RA_---1RE_1LF1LE_1LB1RA_0LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35311239). vm_cast_no_check (eq_refl (Some true)). Qed.

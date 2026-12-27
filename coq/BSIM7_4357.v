(* BSIM7_4357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74741880617 ops=32437162 p=12 *)
Lemma bsim_4357_00 : halts (TM_from_str "1RB1RG_1RC0RC_1LD1RC_0LD1LE_0RA0LF_1RF1LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32437178). vm_cast_no_check (eq_refl (Some true)). Qed.

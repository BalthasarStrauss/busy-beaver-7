(* BSIM7_14121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66012590711 ops=23915447 p=12 *)
Lemma bsim_14121_00 : halts (TM_from_str "1RB0RC_1RC1RA_1LD1LE_1LF1LA_0LD1LC_1RG1LE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23915463). vm_cast_no_check (eq_refl (Some true)). Qed.

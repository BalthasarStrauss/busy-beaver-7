(* BSIM7_15851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86344154290 ops=21084392 p=12 *)
Lemma bsim_15851_00 : halts (TM_from_str "1RB0LB_1RC0LE_1LD1RC_0RE1LA_0LG1LF_1RF0RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21084408). vm_cast_no_check (eq_refl (Some true)). Qed.

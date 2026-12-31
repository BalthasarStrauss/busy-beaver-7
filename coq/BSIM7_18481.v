(* BSIM7_18481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80008483205203 ops=20330915 p=12 *)
Lemma bsim_18481_00 : halts (TM_from_str "1RB0RC_1RC1RF_1LD0RA_0LB1RE_---0RC_0LG1RD_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20330931). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_4709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58380020024914 ops=31690090 p=6 *)
Lemma bsim_4709_00 : halts (TM_from_str "1RB---_1RC1LG_1RD0RC_1LE1LB_0RF1RE_1LG1RA_0LB0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31690106). vm_cast_no_check (eq_refl (Some true)). Qed.

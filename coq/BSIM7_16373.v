(* BSIM7_16373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=293816144713 ops=21133320 p=8 *)
Lemma bsim_16373_00 : halts (TM_from_str "1RB0RE_1LB1RC_---1RD_0LE0RA_1LG0RF_1LE0LD_1RC1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21133336). vm_cast_no_check (eq_refl (Some true)). Qed.

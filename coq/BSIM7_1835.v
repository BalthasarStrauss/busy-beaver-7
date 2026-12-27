(* BSIM7_1835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21836939810 ops=26740683 p=7 *)
Lemma bsim_1835_00 : halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1LE1RE_0RA1LF_0LG1RA_0LB1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26740699). vm_cast_no_check (eq_refl (Some true)). Qed.

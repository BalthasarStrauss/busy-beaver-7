(* BSIM7_15896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18504170128 ops=26740684 p=7 *)
Lemma bsim_15896_00 : halts (TM_from_str "1RB0LF_1RC0RD_1RD1RA_1LE1RE_0RA0LC_0LG---_0LB1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26740700). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_14889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891208147608 ops=25633738 p=12 *)
Lemma bsim_14889_00 : halts (TM_from_str "1RB0LG_1RC---_1LC0RD_0RF1RE_1LD1LF_0LA1RA_1LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633754). vm_cast_no_check (eq_refl (Some true)). Qed.

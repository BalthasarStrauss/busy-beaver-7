(* BSIM7_1265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164671254880070 ops=20306528 p=12 *)
Lemma bsim_1265_00 : halts (TM_from_str "1RB0LF_1RC0LG_0RD1RE_0LE1RD_1LA0RA_---1LG_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.

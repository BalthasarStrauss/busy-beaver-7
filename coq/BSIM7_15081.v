(* BSIM7_15081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188632452 ops=26166416 p=12 *)
Lemma bsim_15081_00 : halts (TM_from_str "1RB0LF_1RC1LC_1LD1RE_1RE1LD_1RG1RA_0RE1LA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

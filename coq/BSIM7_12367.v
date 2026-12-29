(* BSIM7_12367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138122666825128 ops=34820317 p=12 *)
Lemma bsim_12367_00 : halts (TM_from_str "1RB0RD_1RC1RG_1LD0RE_1RA0LC_0LF---_0LB0LD_1LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34820333). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4529418777846 ops=63623737 p=12 *)
Lemma bsim_398_00 : halts (TM_from_str "1RB---_1RC0LC_1RD0RB_0LE1RB_0LA1LF_1LG0LF_1LD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63623753). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_3531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6670991222812 ops=28799984 p=12 *)
Lemma bsim_3531_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_1LD0RE_1LC0LF_0LG---_1LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28800000). vm_cast_no_check (eq_refl (Some true)). Qed.

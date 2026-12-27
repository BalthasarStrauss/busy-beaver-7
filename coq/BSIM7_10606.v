(* BSIM7_10606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43923937436917 ops=28747408 p=12 *)
Lemma bsim_10606_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1RB_1LE0LC_0LA0LF_1LE0LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28747424). vm_cast_no_check (eq_refl (Some true)). Qed.

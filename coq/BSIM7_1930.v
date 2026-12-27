(* BSIM7_1930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78926613674395 ops=27912217 p=12 *)
Lemma bsim_1930_00 : halts (TM_from_str "1RB0RG_0RC0RB_1LD1LA_1LE0LD_0LF1LC_1LA0LA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27912233). vm_cast_no_check (eq_refl (Some true)). Qed.

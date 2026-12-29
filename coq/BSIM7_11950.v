(* BSIM7_11950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24309331904125 ops=22683497 p=12 *)
Lemma bsim_11950_00 : halts (TM_from_str "1RB---_1RC0RE_0RD1LD_0LE1LA_1LF1LC_0RG0LF_1RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22683513). vm_cast_no_check (eq_refl (Some true)). Qed.

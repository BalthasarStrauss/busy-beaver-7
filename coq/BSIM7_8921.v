(* BSIM7_8921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168916384736775 ops=41071962 p=12 *)
Lemma bsim_8921_00 : halts (TM_from_str "1RB0RE_1LC1RB_1LA1RD_1LG0RB_0LC0LF_1LE0LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41071978). vm_cast_no_check (eq_refl (Some true)). Qed.

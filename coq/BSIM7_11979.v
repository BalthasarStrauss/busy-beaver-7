(* BSIM7_11979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72253822324 ops=26164531 p=12 *)
Lemma bsim_11979_00 : halts (TM_from_str "1RB0RD_1LC0LG_1RE1LD_1LC0LF_1LA0RA_1LE0LG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164547). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_10300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124677993915791 ops=43965571 p=12 *)
Lemma bsim_10300_00 : halts (TM_from_str "1RB1LC_1LA1RE_0LD0LC_1LA1RA_0RF0RB_1RC0RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43965587). vm_cast_no_check (eq_refl (Some true)). Qed.

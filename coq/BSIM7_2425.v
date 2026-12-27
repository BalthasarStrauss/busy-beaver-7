(* BSIM7_2425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28730931108360 ops=33564854 p=12 *)
Lemma bsim_2425_00 : halts (TM_from_str "1RB0RG_1RC1RA_0LD0RA_---1LE_1LF1LE_1LA1LC_1LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33564870). vm_cast_no_check (eq_refl (Some true)). Qed.

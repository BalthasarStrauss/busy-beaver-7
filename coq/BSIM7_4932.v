(* BSIM7_4932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13732629372982 ops=28720429 p=12 *)
Lemma bsim_4932_00 : halts (TM_from_str "1RB0RF_1RC0RA_1LD1LC_0LE0LC_1RA0LG_1LA0RA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28720445). vm_cast_no_check (eq_refl (Some true)). Qed.

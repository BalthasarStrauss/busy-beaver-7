(* BSIM7_16963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16682785978408 ops=23453584 p=12 *)
Lemma bsim_16963_00 : halts (TM_from_str "1RB1LG_1RC0RA_0LD1RE_1LB1LD_0RC0LF_1LA1LE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23453600). vm_cast_no_check (eq_refl (Some true)). Qed.

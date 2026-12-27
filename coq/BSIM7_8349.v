(* BSIM7_8349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219498101569 ops=39186572 p=12 *)
Lemma bsim_8349_00 : halts (TM_from_str "1RB1RC_0RC0RA_1LD0LF_1LE1RG_1LA0LB_---1LE_1RD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39186588). vm_cast_no_check (eq_refl (Some true)). Qed.

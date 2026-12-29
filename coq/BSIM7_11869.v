(* BSIM7_11869.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11869) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43563027200678 ops=31017906 p=12 *)
Lemma bsim_11869_00 : halts (TM_from_str "1RB1LF_0LC1RA_0LE0LD_1LC1RD_1LA0LA_0LG0RB_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31017922). vm_cast_no_check (eq_refl (Some true)). Qed.

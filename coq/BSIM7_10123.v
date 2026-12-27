(* BSIM7_10123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13998489336509 ops=29944710 p=12 *)
Lemma bsim_10123_00 : halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_1LC1LF_1LA0RD_1LG---_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29944726). vm_cast_no_check (eq_refl (Some true)). Qed.

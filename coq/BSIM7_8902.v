(* BSIM7_8902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509466230021 ops=40998189 p=6 *)
Lemma bsim_8902_00 : halts (TM_from_str "1RB0LB_1LC0RG_1RA0LD_1LE0RB_0RE0LF_1LA1LG_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 40998205). vm_cast_no_check (eq_refl (Some true)). Qed.

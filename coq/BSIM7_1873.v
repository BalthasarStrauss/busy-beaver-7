(* BSIM7_1873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656112611805 ops=27139717 p=12 *)
Lemma bsim_1873_00 : halts (TM_from_str "1RB0RA_1LC0RC_0LE0LD_1RA0LB_0RD0LF_1LG0RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_6349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464756722474 ops=35073021 p=12 *)
Lemma bsim_6349_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_1LC0LG_0LF1LD_1LA1LC_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073037). vm_cast_no_check (eq_refl (Some true)). Qed.

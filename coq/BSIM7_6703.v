(* BSIM7_6703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23025280312575 ops=26129679 p=12 *)
Lemma bsim_6703_00 : halts (TM_from_str "1RB1LF_1LC1RA_0LE1LD_1LB0LC_1LA1LC_1LG0RB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26129695). vm_cast_no_check (eq_refl (Some true)). Qed.

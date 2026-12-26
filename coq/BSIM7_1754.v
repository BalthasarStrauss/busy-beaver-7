(* BSIM7_1754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32666744625087 ops=25872724 p=9 *)
Lemma bsim_1754_00 : halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1RE0RB_1LF1RA_1LG0LC_0LB0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25872740). vm_cast_no_check (eq_refl (Some true)). Qed.

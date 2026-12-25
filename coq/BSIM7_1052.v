(* BSIM7_1052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=989189755173094 ops=88247913 p=12 *)
Lemma bsim_1052_00 : halts (TM_from_str "1RB1LC_1LC---_1LF0RD_1RG0RE_1RC1LF_1LE0LF_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 88247929). vm_cast_no_check (eq_refl (Some true)). Qed.

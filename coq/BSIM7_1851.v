(* BSIM7_1851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43084570638699 ops=26973169 p=12 *)
Lemma bsim_1851_00 : halts (TM_from_str "1RB1LC_1LA0RC_1LB0RD_1LE1RC_1LF0LF_0LB1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26973185). vm_cast_no_check (eq_refl (Some true)). Qed.

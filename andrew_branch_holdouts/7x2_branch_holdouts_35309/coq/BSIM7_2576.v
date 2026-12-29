(* BSIM7_2576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906569338321 ops=17839212 p=12 *)
Lemma bsim_2576_00 : halts (TM_from_str "1RB0RA_1LC0LE_1RA1LD_1LE1LF_0LC0RC_0LD1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17839228). vm_cast_no_check (eq_refl (Some true)). Qed.

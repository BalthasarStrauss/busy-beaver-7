(* BSIM7_4075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22653188031570 ops=43083567 p=9 *)
Lemma bsim_4075_00 : halts (TM_from_str "1RB0RE_1LC0LF_0LD1LB_1LE0LG_1RA0RE_1LC1LC_0LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 43083583). vm_cast_no_check (eq_refl (Some true)). Qed.

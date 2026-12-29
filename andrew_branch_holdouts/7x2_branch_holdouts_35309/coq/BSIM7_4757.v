(* BSIM7_4757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104519074527 ops=58399245 p=12 *)
Lemma bsim_4757_00 : halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LC0RE_1LF1RD_1LG0LB_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58399261). vm_cast_no_check (eq_refl (Some true)). Qed.

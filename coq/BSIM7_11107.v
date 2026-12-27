(* BSIM7_11107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=460650733396 ops=32806515 p=8 *)
Lemma bsim_11107_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA0LF_1RB0LB_1LD0LG_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32806531). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_7028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=460650733396 ops=32806515 p=8 *)
Lemma bsim_7028_00 : halts (TM_from_str "1RB0LB_1LC0RE_1LD0LB_1LE0LF_1RB1RA_1LD0LG_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32806531). vm_cast_no_check (eq_refl (Some true)). Qed.

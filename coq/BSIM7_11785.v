(* BSIM7_11785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23860730994992 ops=23058383 p=12 *)
Lemma bsim_11785_00 : halts (TM_from_str "1RB0RE_0LC0RE_1RA1LD_1LB0LF_0RA0RC_1LD1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23058399). vm_cast_no_check (eq_refl (Some true)). Qed.

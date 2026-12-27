(* BSIM7_3446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35074239090 ops=39253417 p=8 *)
Lemma bsim_3446_00 : halts (TM_from_str "1RB1LE_0RC0RA_1LD0RE_1RA0LF_0LC0RD_1LA0LG_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39253433). vm_cast_no_check (eq_refl (Some true)). Qed.

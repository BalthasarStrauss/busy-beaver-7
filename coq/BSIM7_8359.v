(* BSIM7_8359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35073937638 ops=39253417 p=8 *)
Lemma bsim_8359_00 : halts (TM_from_str "1RB1LE_0RC0RA_1LD0RE_1RA0LF_0LC0RD_1LA0LG_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39253433). vm_cast_no_check (eq_refl (Some true)). Qed.

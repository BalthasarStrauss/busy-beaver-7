(* BSIM7_7693.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11692799365783365 ops=464766705 p=12 *)
Lemma bsim_7693_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1RD_1LA0RF_0LD0LF_1LE0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 464766721). vm_cast_no_check (eq_refl (Some true)). Qed.

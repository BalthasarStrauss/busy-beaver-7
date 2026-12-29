(* BSIM7_7810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3543439466453 ops=484504322 p=6 *)
Lemma bsim_7810_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE0LG_1LA0LF_1LE0LC_0LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 484504338). vm_cast_no_check (eq_refl (Some true)). Qed.

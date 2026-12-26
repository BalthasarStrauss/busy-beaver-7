(* BSIM7_1722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100609101582267 ops=25517305 p=12 *)
Lemma bsim_1722_00 : halts (TM_from_str "1RB0LF_0RC0RB_1RD1LG_1LE1RB_1LA0LE_0LG1RD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25517321). vm_cast_no_check (eq_refl (Some true)). Qed.

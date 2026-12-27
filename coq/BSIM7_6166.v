(* BSIM7_6166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107557969396396 ops=31509899 p=7 *)
Lemma bsim_6166_00 : halts (TM_from_str "1RB0LD_1LC1RE_0RD0RC_0LE1LG_0RF1LC_0LG0LE_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31509915). vm_cast_no_check (eq_refl (Some true)). Qed.

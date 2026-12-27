(* BSIM7_5326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516775 ops=34342108 p=7 *)
Lemma bsim_5326_00 : halts (TM_from_str "1RB0LF_0LC1RE_0LD0LD_1LA0RD_0RC1LD_0LE1LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

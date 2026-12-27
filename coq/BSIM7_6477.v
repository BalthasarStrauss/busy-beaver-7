(* BSIM7_6477.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87639831511007 ops=34103007 p=7 *)
Lemma bsim_6477_00 : halts (TM_from_str "1RB0LF_0RC1RD_1LD0LE_0RC1LE_1LA0RE_0LD1LG_0RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.

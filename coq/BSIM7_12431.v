(* BSIM7_12431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19006403257359 ops=21122360 p=12 *)
Lemma bsim_12431_00 : halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_1LA0LF_1RB0RE_1RF1LD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21122376). vm_cast_no_check (eq_refl (Some true)). Qed.

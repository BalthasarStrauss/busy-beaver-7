(* BSIM7_13476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33686796328048 ops=20386963 p=7 *)
Lemma bsim_13476_00 : halts (TM_from_str "1RB1LE_1LC1RE_1LD0LC_0RB1LG_0RF0RB_1RA0RC_0LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20386979). vm_cast_no_check (eq_refl (Some true)). Qed.

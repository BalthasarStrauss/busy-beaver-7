(* BSIM7_6848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=41586855853 ops=26827743 p=12 *)
Lemma bsim_6848_00 : ~ halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LG_1RF1LE_0RA0RB_1LG0LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 26827759). vm_cast_no_check (eq_refl (Some false)). Qed.

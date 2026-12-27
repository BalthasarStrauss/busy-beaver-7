(* BSIM7_3077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=9440262615828 ops=36763903 p=12 *)
Lemma bsim_3077_00 : ~ halts (TM_from_str "1RB1RF_0RC0RB_1LC1LD_1RE0RD_---0RA_0RF1LG_1LA0LG") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 36763919). vm_cast_no_check (eq_refl (Some false)). Qed.

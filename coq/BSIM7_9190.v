(* BSIM7_9190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=97655204014 ops=36487113 p=12 *)
Lemma bsim_9190_00 : ~ halts (TM_from_str "1RB1LA_1LC1RD_1RF1RA_0LC0LE_0RB1LD_1RG0RE_---0RC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 36487129). vm_cast_no_check (eq_refl (Some false)). Qed.

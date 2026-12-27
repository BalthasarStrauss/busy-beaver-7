(* BSIM7_7912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=34212239420 ops=33830237 p=10 *)
Lemma bsim_7912_00 : ~ halts (TM_from_str "1RB0RF_1LC1RB_1RA0LD_1LE1LD_1LB0RG_---0RE_0LC0RB") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 33830253). vm_cast_no_check (eq_refl (Some false)). Qed.

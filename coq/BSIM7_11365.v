(* BSIM7_11365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=92715664053134 ops=47026043 p=4 *)
Lemma bsim_11365_00 : ~ halts (TM_from_str "1RB1RF_1LC---_0LC1LD_1LE0RE_1RA0LG_1RF1RD_0RC1LG") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 47026059). vm_cast_no_check (eq_refl (Some false)). Qed.

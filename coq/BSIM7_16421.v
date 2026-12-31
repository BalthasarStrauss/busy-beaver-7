(* BSIM7_16421.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=32241549230 ops=21760660 p=12 *)
Lemma bsim_16421_00 : ~ halts (TM_from_str "1RB1RD_0LC1LG_1LD1LB_1LE0RA_1RF1LD_1LB1RF_---1RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21760676). vm_cast_no_check (eq_refl (Some false)). Qed.

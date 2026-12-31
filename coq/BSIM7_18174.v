(* BSIM7_18174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=32241536020 ops=21760660 p=12 *)
Lemma bsim_18174_00 : ~ halts (TM_from_str "1RB1RD_0LC1LG_1LD1LB_1LE0RA_1RF1LD_1LA1RF_---1RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21760676). vm_cast_no_check (eq_refl (Some false)). Qed.

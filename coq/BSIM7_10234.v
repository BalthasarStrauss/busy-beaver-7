(* BSIM7_10234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=118361848816 ops=43866947 p=12 *)
Lemma bsim_10234_00 : ~ halts (TM_from_str "1RB1RF_1RC0RD_1LD1LF_1RG1RE_1LB1LE_1RA0LC_---0RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 43866963). vm_cast_no_check (eq_refl (Some false)). Qed.

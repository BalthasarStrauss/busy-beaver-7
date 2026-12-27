(* BSIM7_2795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=229500850783 ops=35073289 p=10 *)
Lemma bsim_2795_00 : ~ halts (TM_from_str "1RB0RF_0RC0RA_1RD1RE_1LC---_1RG1LF_0LC0LE_1RA1RF") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 35073305). vm_cast_no_check (eq_refl (Some false)). Qed.

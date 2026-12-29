(* BSIM7_3979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=2086563142 ops=36837059 p=12 *)
Lemma bsim_3979_00 : ~ halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_0RG---_1RA1LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 36837075). vm_cast_no_check (eq_refl (Some false)). Qed.

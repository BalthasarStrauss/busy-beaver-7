(* BSIM7_3977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=2086563142 ops=36837059 p=12 *)
Lemma bsim_3977_00 : ~ halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB1RF_0RG---_1RE1LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 36837075). vm_cast_no_check (eq_refl (Some false)). Qed.

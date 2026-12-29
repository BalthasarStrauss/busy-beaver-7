(* BSIM7_2742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=2931451961 ops=21991192 p=12 *)
Lemma bsim_2742_00 : ~ halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_0LG---_1LC1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21991208). vm_cast_no_check (eq_refl (Some false)). Qed.

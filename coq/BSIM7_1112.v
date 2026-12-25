(* BSIM7_1112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=2878298410303 ops=4834751 p=12 *)
Lemma bsim_1112_00 : ~ halts (TM_from_str "1RB1RG_1LC0RG_1RC0RD_1LF1LE_1LD---_1LA0LG_0LA0RB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 4834767). vm_cast_no_check (eq_refl (Some false)). Qed.

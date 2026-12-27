(* BSIM7_7965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=167065419681 ops=34989338 p=10 *)
Lemma bsim_7965_00 : ~ halts (TM_from_str "1RB1LA_0RC0RG_1LD1LE_1LC0LC_1RF0LA_0RD0RE_---0RC") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 34989354). vm_cast_no_check (eq_refl (Some false)). Qed.

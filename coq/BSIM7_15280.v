(* BSIM7_15280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=34836094155090 ops=26385121 p=10 *)
Lemma bsim_15280_00 : ~ halts (TM_from_str "1RB1RF_1LC1LD_0RA0LC_---1LE_1LB0RG_0LG1RE_0RG1RA") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 26385137). vm_cast_no_check (eq_refl (Some false)). Qed.

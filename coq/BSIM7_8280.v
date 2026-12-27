(* BSIM7_8280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=137418940468 ops=38938515 p=8 *)
Lemma bsim_8280_00 : ~ halts (TM_from_str "1RB1LC_1LA---_1RD1LE_0LA0RC_1RF0LC_1RG1RE_1RA0RD") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 38938531). vm_cast_no_check (eq_refl (Some false)). Qed.

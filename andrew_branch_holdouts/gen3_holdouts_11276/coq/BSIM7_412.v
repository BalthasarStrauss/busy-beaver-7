(* BSIM7_412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=449345473080 ops=3220286 p=12 *)
Lemma bsim_412_00 : ~ halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1LC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 3220302). vm_cast_no_check (eq_refl (Some false)). Qed.

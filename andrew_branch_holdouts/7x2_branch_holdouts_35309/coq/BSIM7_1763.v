(* BSIM7_1763.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=57527584656 ops=1190358 p=12 *)
Lemma bsim_1763_00 : ~ halts (TM_from_str "1RB0RF_1LC1RF_0RF0LD_1RE0LC_1RE1RA_1LG0RE_0LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1190374). vm_cast_no_check (eq_refl (Some false)). Qed.

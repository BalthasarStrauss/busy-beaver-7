(* BSIM7_4678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164671347279539 ops=26690097 p=12 *)
Lemma bsim_4678_00 : halts (TM_from_str "1RB---_0LC1RB_1LD1LC_0LE1LF_0RF1LE_1RG0LA_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26690113). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_12762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5745306811257 ops=39311022 p=10 *)
Lemma bsim_12762_00 : halts (TM_from_str "1RB0LE_1LC0RE_1LA1LD_1LB---_1LD0RF_0RC0RG_0LE0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39311038). vm_cast_no_check (eq_refl (Some true)). Qed.

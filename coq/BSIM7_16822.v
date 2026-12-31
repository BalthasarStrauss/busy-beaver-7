(* BSIM7_16822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20973677889688 ops=23058670 p=8 *)
Lemma bsim_16822_00 : halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_0LC1LD_0LA1RF_1LG1RA_1RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058686). vm_cast_no_check (eq_refl (Some true)). Qed.

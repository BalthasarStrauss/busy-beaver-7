(* BSIM7_16824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25634425398223 ops=23058670 p=8 *)
Lemma bsim_16824_00 : halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_0LC1LD_1RA1RG_0LC1RA_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058686). vm_cast_no_check (eq_refl (Some true)). Qed.

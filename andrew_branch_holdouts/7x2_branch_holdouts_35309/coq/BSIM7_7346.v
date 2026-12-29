(* BSIM7_7346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3182575520211707 ops=281208710 p=12 *)
Lemma bsim_7346_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LC_1RA1RF_0RE1RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 281208726). vm_cast_no_check (eq_refl (Some true)). Qed.

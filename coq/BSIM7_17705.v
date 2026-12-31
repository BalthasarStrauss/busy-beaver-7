(* BSIM7_17705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17194206211686 ops=20943135 p=12 *)
Lemma bsim_17705_00 : halts (TM_from_str "1RB0RD_1LC1RE_0LD1LC_1RE0LC_1RA0RF_0RG1RE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20943151). vm_cast_no_check (eq_refl (Some true)). Qed.

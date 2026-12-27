(* BSIM7_9812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=236276364767 ops=43017228 p=12 *)
Lemma bsim_9812_00 : halts (TM_from_str "1RB1LA_1LC1RE_1RF0RD_1RG0LE_1RC1LD_1LA1RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43017244). vm_cast_no_check (eq_refl (Some true)). Qed.

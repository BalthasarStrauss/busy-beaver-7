(* BSIM7_16410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17299365208814 ops=21694227 p=10 *)
Lemma bsim_16410_00 : halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1RE1RE_1LG0RF_1LC0RA_0RD0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21694243). vm_cast_no_check (eq_refl (Some true)). Qed.

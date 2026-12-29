(* BSIM7_15339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21543180058873 ops=25285454 p=12 *)
Lemma bsim_15339_00 : halts (TM_from_str "1RB1RE_1RC0RF_0RD0LD_0LE1LA_1LC0LA_0RA1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25285470). vm_cast_no_check (eq_refl (Some true)). Qed.

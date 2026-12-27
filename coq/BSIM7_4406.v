(* BSIM7_4406.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53299321556 ops=21901127 p=9 *)
Lemma bsim_4406_00 : halts (TM_from_str "1RB0RF_1LC0RE_1LE1LD_0RE0LG_0RA0LB_0RD1RG_1RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21901143). vm_cast_no_check (eq_refl (Some true)). Qed.

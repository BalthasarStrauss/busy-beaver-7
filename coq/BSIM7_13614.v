(* BSIM7_13614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53382030214201 ops=21011048 p=12 *)
Lemma bsim_13614_00 : halts (TM_from_str "1RB1RE_1LC1RE_1LD0LC_1RA1LA_1RF0LC_0RD1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21011064). vm_cast_no_check (eq_refl (Some true)). Qed.

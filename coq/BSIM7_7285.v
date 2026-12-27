(* BSIM7_7285.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27441758842753 ops=29850315 p=12 *)
Lemma bsim_7285_00 : halts (TM_from_str "1RB1RE_1LC0RF_0LD0LB_1RE1LC_1RA0RG_1LB1RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850331). vm_cast_no_check (eq_refl (Some true)). Qed.

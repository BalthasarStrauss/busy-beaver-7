(* BSIM7_3736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24392668637511 ops=29850315 p=12 *)
Lemma bsim_3736_00 : halts (TM_from_str "1RB1RE_1LC0RF_0LD0LB_1RE1LC_1RA1RG_1LB1RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850331). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_9041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163469915434 ops=41411843 p=12 *)
Lemma bsim_9041_00 : halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_1LC0LD_0RF0LA_1RA1LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411859). vm_cast_no_check (eq_refl (Some true)). Qed.

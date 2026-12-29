(* BSIM7_6798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18527338450 ops=210270212 p=12 *)
Lemma bsim_6798_00 : halts (TM_from_str "1RB0LE_0RC0RG_1RD0LA_1RE1RA_1LC1RF_1RE0RD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 210270228). vm_cast_no_check (eq_refl (Some true)). Qed.

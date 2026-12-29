(* BSIM7_14630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75053341462835 ops=25528567 p=12 *)
Lemma bsim_14630_00 : halts (TM_from_str "1RB0LE_1LC1RD_1RE1LA_0RF0RC_1LA1RF_0RA1LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25528583). vm_cast_no_check (eq_refl (Some true)). Qed.

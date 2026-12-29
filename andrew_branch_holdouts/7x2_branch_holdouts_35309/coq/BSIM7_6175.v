(* BSIM7_6175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55786460177 ops=95588094 p=4 *)
Lemma bsim_6175_00 : halts (TM_from_str "1RB0RD_1LC---_1RA1LC_1RF1LE_0LD0LG_0RA0RF_1LB1LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 95588110). vm_cast_no_check (eq_refl (Some true)). Qed.

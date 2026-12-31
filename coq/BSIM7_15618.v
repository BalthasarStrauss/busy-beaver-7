(* BSIM7_15618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58953068581 ops=26834825 p=12 *)
Lemma bsim_15618_00 : halts (TM_from_str "1RB1RD_1LC0LA_0LD1LC_1RA1LE_1RF0LD_---1RG_0RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26834841). vm_cast_no_check (eq_refl (Some true)). Qed.

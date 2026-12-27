(* BSIM7_7972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63262664611 ops=35111285 p=10 *)
Lemma bsim_7972_00 : halts (TM_from_str "1RB---_1LC1LE_1LE0LD_0LC0LG_0RF0LG_0RA1RF_1RG0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35111301). vm_cast_no_check (eq_refl (Some true)). Qed.

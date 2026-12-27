(* BSIM7_9999.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286555251052 ops=43740786 p=12 *)
Lemma bsim_9999_00 : halts (TM_from_str "1RB0RF_0LC1RG_1RF0RD_1LE0LD_1LC0LE_1LC1RA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.

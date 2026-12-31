(* BSIM7_16631.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134730858688098 ops=22525596 p=12 *)
Lemma bsim_16631_00 : halts (TM_from_str "1RB0LG_1LC0RF_1LD1LC_0LE1LA_0RA1LE_0LD0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.

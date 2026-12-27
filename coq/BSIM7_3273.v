(* BSIM7_3273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18327121026 ops=34486580 p=5 *)
Lemma bsim_3273_00 : halts (TM_from_str "1RB1LE_1LC0RF_0RA1LD_1LC1RB_0LC---_1RG0RD_1LA1RF") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 34486596). vm_cast_no_check (eq_refl (Some true)). Qed.

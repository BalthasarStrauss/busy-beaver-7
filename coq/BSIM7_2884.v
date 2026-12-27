(* BSIM7_2884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=353173537390698 ops=35995263 p=12 *)
Lemma bsim_2884_00 : halts (TM_from_str "1RB1RC_0RC0RG_0LD0RF_1LE0LD_1RC0LE_0RA1RD_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35995279). vm_cast_no_check (eq_refl (Some true)). Qed.

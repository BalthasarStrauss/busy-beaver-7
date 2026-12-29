(* BSIM7_12188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311068916438 ops=34796012 p=12 *)
Lemma bsim_12188_00 : halts (TM_from_str "1RB0LD_1RC0LE_1LD1RG_1LA0LD_1RG0RF_1RE---_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34796028). vm_cast_no_check (eq_refl (Some true)). Qed.

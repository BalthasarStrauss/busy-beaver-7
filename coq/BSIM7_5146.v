(* BSIM7_5146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117411388941487 ops=27933845 p=12 *)
Lemma bsim_5146_00 : halts (TM_from_str "1RB1RA_0RC0RD_1LD0RF_1LE1RE_1RA0LE_0RG1LE_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27933861). vm_cast_no_check (eq_refl (Some true)). Qed.

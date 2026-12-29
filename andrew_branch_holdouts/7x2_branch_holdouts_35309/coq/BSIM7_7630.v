(* BSIM7_7630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055913201107734 ops=436983028 p=12 *)
Lemma bsim_7630_00 : halts (TM_from_str "1RB0RB_0RC0RG_1RD0LA_1LE1RB_0RF0LE_0LD1RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 436983044). vm_cast_no_check (eq_refl (Some true)). Qed.

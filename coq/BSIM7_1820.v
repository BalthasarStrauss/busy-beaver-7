(* BSIM7_1820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27250127828 ops=26557562 p=6 *)
Lemma bsim_1820_00 : halts (TM_from_str "1RB1RG_1RC0RA_1RD0LB_1LE1RC_1LF0LE_0RA0LE_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26557578). vm_cast_no_check (eq_refl (Some true)). Qed.

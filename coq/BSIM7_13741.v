(* BSIM7_13741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11729974321500 ops=20009544 p=12 *)
Lemma bsim_13741_00 : halts (TM_from_str "1RB1RD_1LC1RF_1LE0RA_1RE1LC_0RB0LE_0RG1RA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20009560). vm_cast_no_check (eq_refl (Some true)). Qed.

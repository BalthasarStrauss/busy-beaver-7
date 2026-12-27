(* BSIM7_3839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52157512641857 ops=28229155 p=12 *)
Lemma bsim_3839_00 : halts (TM_from_str "1RB1RG_0LC1RF_0RD1RC_1LE0RC_0LF0LE_1RA1LE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28229171). vm_cast_no_check (eq_refl (Some true)). Qed.

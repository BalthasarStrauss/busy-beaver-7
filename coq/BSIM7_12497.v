(* BSIM7_12497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86152406087750 ops=28788720 p=10 *)
Lemma bsim_12497_00 : halts (TM_from_str "1RB0RC_0RC1RA_1LD1RF_1LE0RA_1RB0LE_1RG0RD_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28788736). vm_cast_no_check (eq_refl (Some true)). Qed.

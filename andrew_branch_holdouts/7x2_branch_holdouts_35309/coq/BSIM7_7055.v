(* BSIM7_7055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1426664419641 ops=263254055 p=6 *)
Lemma bsim_7055_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB1RG_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 263254071). vm_cast_no_check (eq_refl (Some true)). Qed.

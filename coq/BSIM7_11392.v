(* BSIM7_11392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163611297546 ops=47225503 p=12 *)
Lemma bsim_11392_00 : halts (TM_from_str "1RB1LD_1RC1RD_1LD1RG_1RF0LE_1LD0LE_0RA0LB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47225519). vm_cast_no_check (eq_refl (Some true)). Qed.

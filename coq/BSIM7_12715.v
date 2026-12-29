(* BSIM7_12715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37386323173 ops=32425220 p=12 *)
Lemma bsim_12715_00 : halts (TM_from_str "1RB0RB_0LC1RF_---1LD_1LE1RD_1RA0LG_1RD0RD_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425236). vm_cast_no_check (eq_refl (Some true)). Qed.

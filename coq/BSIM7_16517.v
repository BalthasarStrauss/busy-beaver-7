(* BSIM7_16517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17304104825026 ops=22135641 p=9 *)
Lemma bsim_16517_00 : halts (TM_from_str "1RB0RG_1RC0LC_1LD1RF_0LD0LE_1LB1RD_0RA0RE_0LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.

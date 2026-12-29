(* BSIM7_13545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21337025512620 ops=26969111 p=12 *)
Lemma bsim_13545_00 : halts (TM_from_str "1RB1RD_0LC1RF_1LD0LD_1LE1LG_1LA0LC_0RA0RF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26969127). vm_cast_no_check (eq_refl (Some true)). Qed.

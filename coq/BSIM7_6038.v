(* BSIM7_6038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102165380840780 ops=37189078 p=12 *)
Lemma bsim_6038_00 : halts (TM_from_str "1RB---_1LC1RF_1LE1LD_1LE0RD_0RF0LF_1LG1RD_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37189094). vm_cast_no_check (eq_refl (Some true)). Qed.

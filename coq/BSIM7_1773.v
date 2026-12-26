(* BSIM7_1773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=477346605002 ops=26079539 p=8 *)
Lemma bsim_1773_00 : halts (TM_from_str "1RB---_1RC0RB_0RD0RF_1LE1LB_1LF1LE_0RG0LE_0LG1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26079555). vm_cast_no_check (eq_refl (Some true)). Qed.

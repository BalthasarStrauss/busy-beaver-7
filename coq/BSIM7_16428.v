(* BSIM7_16428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63974795926 ops=21815817 p=12 *)
Lemma bsim_16428_00 : halts (TM_from_str "1RB0LB_1RC0LE_1LD1RC_1LF1LA_0LG0RC_1RE1RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815833). vm_cast_no_check (eq_refl (Some true)). Qed.

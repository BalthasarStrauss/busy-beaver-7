(* BSIM7_3299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586158060975 ops=29422097 p=12 *)
Lemma bsim_3299_00 : halts (TM_from_str "1RB1LC_1RC0RB_0LD0LE_1LA0RE_1LF0RD_0RA1LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29422113). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_1476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52533858284 ops=23996346 p=12 *)
Lemma bsim_1476_00 : halts (TM_from_str "1RB1RD_1LB1RC_---0LD_0RG1LE_1RF0LA_1LC1RE_1LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996362). vm_cast_no_check (eq_refl (Some true)). Qed.

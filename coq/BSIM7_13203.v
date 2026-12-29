(* BSIM7_13203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58378416391139 ops=31326503 p=7 *)
Lemma bsim_13203_00 : halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_1LB0RA_1RF0RD_1RA0RG_---0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31326519). vm_cast_no_check (eq_refl (Some true)). Qed.

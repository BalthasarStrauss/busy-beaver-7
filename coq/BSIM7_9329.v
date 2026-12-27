(* BSIM7_9329.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105182107351641 ops=41800051 p=12 *)
Lemma bsim_9329_00 : halts (TM_from_str "1RB1LB_1RC0RF_1LD0RA_0RA1LE_0LD0LE_1LC1RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41800067). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_5232.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82489641810022 ops=25252170 p=12 *)
Lemma bsim_5232_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD1RB_0LB1LE_1LG0RF_---1LD_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25252186). vm_cast_no_check (eq_refl (Some true)). Qed.

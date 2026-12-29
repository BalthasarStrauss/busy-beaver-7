(* BSIM7_15040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70587728075645 ops=22372666 p=8 *)
Lemma bsim_15040_00 : halts (TM_from_str "1RB1LB_1RC0LA_1LD1RF_1RB0LE_---1LA_1LF0RG_0RB1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22372682). vm_cast_no_check (eq_refl (Some true)). Qed.

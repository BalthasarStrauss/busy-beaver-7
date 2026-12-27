(* BSIM7_10791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37116225919382 ops=45278362 p=12 *)
Lemma bsim_10791_00 : halts (TM_from_str "1RB0LE_1LC0RD_0RE1LA_1RB1RD_1LF1RF_1LG0LA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45278378). vm_cast_no_check (eq_refl (Some true)). Qed.

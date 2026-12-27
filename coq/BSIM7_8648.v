(* BSIM7_8648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92046606394698 ops=38586944 p=12 *)
Lemma bsim_8648_00 : halts (TM_from_str "1RB---_0RC0LB_1LD0LA_1LE0LG_1LB1RF_0RG1LG_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38586960). vm_cast_no_check (eq_refl (Some true)). Qed.

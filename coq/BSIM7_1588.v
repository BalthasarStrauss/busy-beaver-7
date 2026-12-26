(* BSIM7_1588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301625918603 ops=24826835 p=12 *)
Lemma bsim_1588_00 : halts (TM_from_str "1RB0RA_1RC0LF_0RD0LA_1LE0RA_0RE1RF_1LB1RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.

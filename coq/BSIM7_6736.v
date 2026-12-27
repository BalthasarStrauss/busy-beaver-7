(* BSIM7_6736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65128428000 ops=30074116 p=12 *)
Lemma bsim_6736_00 : halts (TM_from_str "1RB1LE_1RC1RA_0LD1RF_1RA1LD_0LA0RA_0RG0LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30074132). vm_cast_no_check (eq_refl (Some true)). Qed.

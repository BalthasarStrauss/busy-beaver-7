(* BSIM7_10329.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=435581766106 ops=44039929 p=10 *)
Lemma bsim_10329_00 : halts (TM_from_str "1RB1RG_0RC1RA_0LD1RF_1LE0RB_1RF0LA_0RD1RD_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44039945). vm_cast_no_check (eq_refl (Some true)). Qed.

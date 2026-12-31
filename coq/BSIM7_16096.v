(* BSIM7_16096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119505339851 ops=20163348 p=12 *)
Lemma bsim_16096_00 : halts (TM_from_str "1RB1LC_1LA1RG_1RD1LE_0RB0RC_0LF---_1RD0LG_1LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20163364). vm_cast_no_check (eq_refl (Some true)). Qed.

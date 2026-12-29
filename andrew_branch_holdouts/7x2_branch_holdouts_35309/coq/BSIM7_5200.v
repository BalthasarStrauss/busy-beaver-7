(* BSIM7_5200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148100369806 ops=87816160 p=10 *)
Lemma bsim_5200_00 : halts (TM_from_str "1RB1RD_1RC0RC_0LA1RC_0RE1LD_1LF1LA_0LG---_1RE0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87816176). vm_cast_no_check (eq_refl (Some true)). Qed.

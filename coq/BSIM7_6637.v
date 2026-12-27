(* BSIM7_6637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37037488429 ops=38113934 p=10 *)
Lemma bsim_6637_00 : halts (TM_from_str "1RB---_1RC1LG_0RD0RB_0RE1RD_1LF1RC_0LB1RA_1RF0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38113950). vm_cast_no_check (eq_refl (Some true)). Qed.

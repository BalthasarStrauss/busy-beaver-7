(* BSIM7_10178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=232811641116 ops=38238603 p=4 *)
Lemma bsim_10178_00 : halts (TM_from_str "1RB---_1LC0LG_1RD0RC_1LE0RF_0LB0LD_1RC0LD_1LB0LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 38238619). vm_cast_no_check (eq_refl (Some true)). Qed.

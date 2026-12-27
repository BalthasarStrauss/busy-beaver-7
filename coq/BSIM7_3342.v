(* BSIM7_3342.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=272747801349588 ops=38267096 p=8 *)
Lemma bsim_3342_00 : halts (TM_from_str "1RB1LF_1RC1LF_1LD1RF_1RC1LE_1LB0LD_0RG0RA_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38267112). vm_cast_no_check (eq_refl (Some true)). Qed.

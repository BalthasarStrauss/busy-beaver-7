(* BSIM7_14432.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14432) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64812833589 ops=22072595 p=12 *)
Lemma bsim_14432_00 : halts (TM_from_str "1RB1LD_1LB1LC_1RD0LA_0LA1RE_1RG0RF_1RA1RC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22072611). vm_cast_no_check (eq_refl (Some true)). Qed.

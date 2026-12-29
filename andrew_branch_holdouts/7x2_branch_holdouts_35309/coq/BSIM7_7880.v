(* BSIM7_7880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=434596952862 ops=663656050 p=4 *)
Lemma bsim_7880_00 : halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LB0LA_1RB0RE_1LD1RG_0RF0RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 663656066). vm_cast_no_check (eq_refl (Some true)). Qed.

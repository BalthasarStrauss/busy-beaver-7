(* BSIM7_17877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178244481 ops=25059732 p=6 *)
Lemma bsim_17877_00 : halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LF_0RF0LG_1LA0LA_---0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25059748). vm_cast_no_check (eq_refl (Some true)). Qed.

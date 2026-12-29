(* BSIM7_15063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178248153 ops=25059732 p=6 *)
Lemma bsim_15063_00 : halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE0LG_0RF0LF_---0RA_1LA0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25059748). vm_cast_no_check (eq_refl (Some true)). Qed.

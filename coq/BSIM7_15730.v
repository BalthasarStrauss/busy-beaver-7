(* BSIM7_15730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54240656671 ops=27247098 p=12 *)
Lemma bsim_15730_00 : halts (TM_from_str "1RB1RD_1LC1RA_---0LD_1LE0LA_0RB0LF_1LB1RG_0RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27247114). vm_cast_no_check (eq_refl (Some true)). Qed.

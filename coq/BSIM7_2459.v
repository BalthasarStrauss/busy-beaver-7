(* BSIM7_2459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42539616820179 ops=33924621 p=12 *)
Lemma bsim_2459_00 : halts (TM_from_str "1RB0RG_0RC0RA_1LD1RB_0LE0RG_1LA0LF_1LD---_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33924637). vm_cast_no_check (eq_refl (Some true)). Qed.

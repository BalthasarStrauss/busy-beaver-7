(* BSIM7_11900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66695520929 ops=33530262 p=12 *)
Lemma bsim_11900_00 : halts (TM_from_str "1RB1LG_0RC0RA_1LD0RD_1LE---_1RG1LF_1LE0LA_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33530278). vm_cast_no_check (eq_refl (Some true)). Qed.

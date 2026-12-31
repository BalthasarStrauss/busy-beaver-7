(* BSIM7_16237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35311548585 ops=21045697 p=12 *)
Lemma bsim_16237_00 : halts (TM_from_str "1RB1LF_0RC0RA_1LD1RG_1LE0LA_1RD1LD_1RE0LB_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21045713). vm_cast_no_check (eq_refl (Some true)). Qed.

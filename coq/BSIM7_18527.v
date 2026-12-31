(* BSIM7_18527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35750729558876 ops=20975843 p=6 *)
Lemma bsim_18527_00 : halts (TM_from_str "1RB0LF_0RC0RE_1LD1LG_1LE0LB_0RA0LC_1RE---_0LA0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20975859). vm_cast_no_check (eq_refl (Some true)). Qed.

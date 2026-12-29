(* BSIM7_865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89048949116441 ops=42209709 p=12 *)
Lemma bsim_865_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42209725). vm_cast_no_check (eq_refl (Some true)). Qed.

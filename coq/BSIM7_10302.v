(* BSIM7_10302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=335345521674300 ops=43972005 p=8 *)
Lemma bsim_10302_00 : halts (TM_from_str "1RB1RA_1RC0LD_1LD0RD_1RG0LE_---0LF_1RG1LG_1RA0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43972021). vm_cast_no_check (eq_refl (Some true)). Qed.

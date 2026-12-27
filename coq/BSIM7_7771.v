(* BSIM7_7771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528600852064 ops=30254022 p=12 *)
Lemma bsim_7771_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE0LF_1LA0RF_1LD---_0RG1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254038). vm_cast_no_check (eq_refl (Some true)). Qed.

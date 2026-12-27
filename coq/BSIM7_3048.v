(* BSIM7_3048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3048) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4245535577793 ops=35071371 p=12 *)
Lemma bsim_3048_00 : halts (TM_from_str "1RB---_0RC0LD_1RD1RG_1LE0RA_0LF1LF_0RB0LD_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35071387). vm_cast_no_check (eq_refl (Some true)). Qed.

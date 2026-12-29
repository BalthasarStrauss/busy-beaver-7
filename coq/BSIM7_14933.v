(* BSIM7_14933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35303723363 ops=21045697 p=12 *)
Lemma bsim_14933_00 : halts (TM_from_str "1RB---_0RC0RF_1LD0RA_1LE0LF_1RD1LD_1RB1LG_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21045713). vm_cast_no_check (eq_refl (Some true)). Qed.

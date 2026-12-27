(* BSIM7_9520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286607834325 ops=42626953 p=12 *)
Lemma bsim_9520_00 : halts (TM_from_str "1RB0RB_1LC1RF_0LD1RA_1LG1LE_1RC0LE_1RB0LG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42626969). vm_cast_no_check (eq_refl (Some true)). Qed.

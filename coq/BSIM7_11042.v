(* BSIM7_11042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100514314895 ops=23614705 p=9 *)
Lemma bsim_11042_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD---_0LE1LG_0LB0RA_1RB0RF_1RF1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23614721). vm_cast_no_check (eq_refl (Some true)). Qed.

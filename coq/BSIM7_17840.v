(* BSIM7_17840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3265650997970 ops=24926996 p=12 *)
Lemma bsim_17840_00 : halts (TM_from_str "1RB0LE_1RC1RB_1LD0RB_0LG0RA_1LF1LC_1LA0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24927012). vm_cast_no_check (eq_refl (Some true)). Qed.

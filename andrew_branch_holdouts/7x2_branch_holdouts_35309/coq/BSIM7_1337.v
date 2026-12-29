(* BSIM7_1337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367649574828 ops=2392257 p=12 *)
Lemma bsim_1337_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LG_1RF0RA_1LE0LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2392273). vm_cast_no_check (eq_refl (Some true)). Qed.

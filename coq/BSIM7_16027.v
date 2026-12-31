(* BSIM7_16027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209049294103969 ops=27347684 p=12 *)
Lemma bsim_16027_00 : halts (TM_from_str "1RB1LC_1RC1LA_1LD1RF_1RA0LE_1RD0LB_---0RG_0RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27347700). vm_cast_no_check (eq_refl (Some true)). Qed.

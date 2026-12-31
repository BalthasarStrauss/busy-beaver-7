(* BSIM7_16968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5983069150647 ops=23464731 p=8 *)
Lemma bsim_16968_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RF1RD_0RC1LE_0LD1LE_---0RA_1RD0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23464747). vm_cast_no_check (eq_refl (Some true)). Qed.

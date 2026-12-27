(* BSIM7_2627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=420440570620 ops=32050785 p=12 *)
Lemma bsim_2627_00 : halts (TM_from_str "1RB0LC_1LC0RC_1LD0RD_0RF0LE_1LA1LC_---1RG_0LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32050801). vm_cast_no_check (eq_refl (Some true)). Qed.

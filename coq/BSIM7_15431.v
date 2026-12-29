(* BSIM7_15431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21713934488 ops=26261572 p=12 *)
Lemma bsim_15431_00 : halts (TM_from_str "1RB1LE_1RC1RF_1LD0LF_1RA1LA_1LA0LD_1RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26261588). vm_cast_no_check (eq_refl (Some true)). Qed.

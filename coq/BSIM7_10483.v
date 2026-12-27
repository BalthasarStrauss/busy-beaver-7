(* BSIM7_10483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29295878560 ops=44700735 p=6 *)
Lemma bsim_10483_00 : halts (TM_from_str "1RB0LE_1RC0LA_1LD0RF_---0LA_1RA1LF_0LG0RB_1RB0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44700751). vm_cast_no_check (eq_refl (Some true)). Qed.

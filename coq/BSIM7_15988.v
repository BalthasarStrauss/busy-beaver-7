(* BSIM7_15988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15146841002411 ops=23047218 p=5 *)
Lemma bsim_15988_00 : halts (TM_from_str "1RB0LC_1RC0RF_1LD0LG_1LE1LD_0LF1LA_1RB0LA_---0RA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 23047234). vm_cast_no_check (eq_refl (Some true)). Qed.

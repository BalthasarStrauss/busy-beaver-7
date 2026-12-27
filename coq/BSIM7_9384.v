(* BSIM7_9384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123728900191 ops=42154371 p=6 *)
Lemma bsim_9384_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LG1LE_1LF0RF_0RC1LC_---1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42154387). vm_cast_no_check (eq_refl (Some true)). Qed.

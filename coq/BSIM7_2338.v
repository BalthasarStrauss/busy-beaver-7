(* BSIM7_2338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34248426113 ops=32619434 p=12 *)
Lemma bsim_2338_00 : halts (TM_from_str "1RB0LE_1LC1RG_0RE1RD_1LA1RC_1RF1LE_1LA0RD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32619450). vm_cast_no_check (eq_refl (Some true)). Qed.

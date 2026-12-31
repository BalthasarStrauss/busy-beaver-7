(* BSIM7_16042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1480028402102 ops=20302056 p=10 *)
Lemma bsim_16042_00 : halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC1LC_1RA0LC_0RA0RG_---1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20302072). vm_cast_no_check (eq_refl (Some true)). Qed.

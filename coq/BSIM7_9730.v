(* BSIM7_9730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123543156687056 ops=42725178 p=10 *)
Lemma bsim_9730_00 : halts (TM_from_str "1RB1RG_1RC1LF_1LD0LC_1LE1LC_1RF0LF_0RA1RE_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42725194). vm_cast_no_check (eq_refl (Some true)). Qed.

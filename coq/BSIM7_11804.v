(* BSIM7_11804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1433468273298 ops=25514625 p=3 *)
Lemma bsim_11804_00 : halts (TM_from_str "1RB0RD_1RC1RG_1LD0RA_0LA0RE_1LF1LE_1RA0LE_---1RD") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 25514641). vm_cast_no_check (eq_refl (Some true)). Qed.

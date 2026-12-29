(* BSIM7_7518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16111821445179647 ops=378946192 p=12 *)
Lemma bsim_7518_00 : halts (TM_from_str "1RB0RE_1RC0LF_1LD0LA_1LE0LD_1RA0RG_---1LD_1RF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 378946208). vm_cast_no_check (eq_refl (Some true)). Qed.

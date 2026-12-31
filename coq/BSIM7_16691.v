(* BSIM7_16691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59898059706289 ops=22792366 p=12 *)
Lemma bsim_16691_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0RE_1RF0LA_0LF0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22792382). vm_cast_no_check (eq_refl (Some true)). Qed.

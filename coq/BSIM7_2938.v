(* BSIM7_2938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59898040834915 ops=22792366 p=12 *)
Lemma bsim_2938_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0RE_1RF0LA_0LF1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22792382). vm_cast_no_check (eq_refl (Some true)). Qed.

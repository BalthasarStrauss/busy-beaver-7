(* BSIM7_10186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191628194884278 ops=39727673 p=8 *)
Lemma bsim_10186_00 : halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE1RG_0RA1RE_0RF1RC_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39727689). vm_cast_no_check (eq_refl (Some true)). Qed.

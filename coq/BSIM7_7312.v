(* BSIM7_7312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29449128846627 ops=32164025 p=8 *)
Lemma bsim_7312_00 : halts (TM_from_str "1RB0RG_1LC1RE_1RA0LD_1RA0LF_1RB0RB_1LE1RB_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32164041). vm_cast_no_check (eq_refl (Some true)). Qed.

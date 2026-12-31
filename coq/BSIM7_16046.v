(* BSIM7_16046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34667766941 ops=20876762 p=8 *)
Lemma bsim_16046_00 : halts (TM_from_str "1RB0RB_1LC1RA_0LE1LD_0RB0LG_0LF1RE_0RA1LF_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20876778). vm_cast_no_check (eq_refl (Some true)). Qed.

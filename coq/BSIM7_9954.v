(* BSIM7_9954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=252559470792608 ops=43506979 p=12 *)
Lemma bsim_9954_00 : halts (TM_from_str "1RB0RA_1LC0LF_0RC0LD_1LE1LG_0LF0LC_1RA0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43506995). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_12909.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33233105972525 ops=39208825 p=12 *)
Lemma bsim_12909_00 : halts (TM_from_str "1RB1RA_0RC0RA_1LD0RF_1LE0LF_0RA0LD_0RC0LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39208841). vm_cast_no_check (eq_refl (Some true)). Qed.

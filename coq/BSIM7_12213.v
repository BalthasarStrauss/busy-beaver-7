(* BSIM7_12213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65868892116045 ops=38426743 p=12 *)
Lemma bsim_12213_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LC1LD_0LE0RF_1RA1LG_1LA0LF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38426759). vm_cast_no_check (eq_refl (Some true)). Qed.

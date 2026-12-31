(* BSIM7_18241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39209583856 ops=22293003 p=12 *)
Lemma bsim_18241_00 : halts (TM_from_str "1RB1LB_1RC1RE_1LD1RF_1RA1LD_1RB1LF_0RG0LA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_11738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23650338780159 ops=25416678 p=12 *)
Lemma bsim_11738_00 : halts (TM_from_str "1RB0RB_1RC0LD_1LB1RE_1LB0LD_1RF---_0RG0LA_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25416694). vm_cast_no_check (eq_refl (Some true)). Qed.

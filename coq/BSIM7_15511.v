(* BSIM7_15511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58493535730 ops=26624838 p=12 *)
Lemma bsim_15511_00 : halts (TM_from_str "1RB1LF_1RC1RA_0LD1RE_0LA1LD_0RG0RD_1LB0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26624854). vm_cast_no_check (eq_refl (Some true)). Qed.

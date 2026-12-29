(* BSIM7_13485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29200779140814 ops=21254615 p=12 *)
Lemma bsim_13485_00 : halts (TM_from_str "1RB1LD_1RC---_0RD0RF_1RE0RG_1LF1RG_0LA0LF_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21254631). vm_cast_no_check (eq_refl (Some true)). Qed.

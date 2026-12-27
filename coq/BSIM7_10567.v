(* BSIM7_10567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44055221317798 ops=24019958 p=12 *)
Lemma bsim_10567_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LD0RB_0LE0LC_0RA0LG_1RE---_1RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24019974). vm_cast_no_check (eq_refl (Some true)). Qed.

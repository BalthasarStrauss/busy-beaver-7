(* BSIM7_7724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=561977133033402 ops=28974768 p=8 *)
Lemma bsim_7724_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_0LA0LC_0RF---_1LE1RG_0RD1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28974784). vm_cast_no_check (eq_refl (Some true)). Qed.

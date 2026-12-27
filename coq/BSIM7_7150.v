(* BSIM7_7150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40722070098324 ops=27797216 p=12 *)
Lemma bsim_7150_00 : halts (TM_from_str "1RB1LD_0RC1RB_1LD0RE_0LA0LD_1LA0RF_0RG---_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27797232). vm_cast_no_check (eq_refl (Some true)). Qed.

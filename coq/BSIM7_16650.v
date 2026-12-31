(* BSIM7_16650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53379313136484 ops=22626760 p=12 *)
Lemma bsim_16650_00 : halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LE1LF_1LA1LD_0RA0LG_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22626776). vm_cast_no_check (eq_refl (Some true)). Qed.

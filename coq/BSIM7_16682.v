(* BSIM7_16682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35203477007844 ops=21592715 p=12 *)
Lemma bsim_16682_00 : halts (TM_from_str "1RB0LC_1LA---_1LD0RF_0LE1LD_0LF1LD_1RG0LA_1RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21592731). vm_cast_no_check (eq_refl (Some true)). Qed.

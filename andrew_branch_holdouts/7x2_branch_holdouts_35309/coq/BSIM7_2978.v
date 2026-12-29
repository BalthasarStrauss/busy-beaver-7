(* BSIM7_2978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136513390 ops=26151919 p=12 *)
Lemma bsim_2978_00 : halts (TM_from_str "1RB1RA_0RC0LA_0LD1RF_1LE---_1RD0LF_1LG0RC_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.

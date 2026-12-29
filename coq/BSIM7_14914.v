(* BSIM7_14914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54156301503 ops=26151919 p=12 *)
Lemma bsim_14914_00 : halts (TM_from_str "1RB1LD_0RC1RB_0LD1RF_1LE1LF_---0LF_1LG0RC_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.

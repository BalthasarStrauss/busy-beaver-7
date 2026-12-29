(* BSIM7_12688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112192851592 ops=28892817 p=12 *)
Lemma bsim_12688_00 : halts (TM_from_str "1RB1LD_1RC1RA_1RD1RB_0LE0RF_0LA1LF_1RG1LE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28892833). vm_cast_no_check (eq_refl (Some true)). Qed.

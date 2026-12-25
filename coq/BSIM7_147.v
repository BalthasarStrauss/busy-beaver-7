(* BSIM7_147.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147623721788425 ops=77838892 p=12 *)
Lemma bsim_147_00 : halts (TM_from_str "1RB0LD_1RC0LF_1LC0RA_1LE---_1RB0LB_1LG0RA_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77838908). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=98525218569 ops=82240094 p=4 *)
Lemma bsim_147_01 : halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_1RE1RB_1LE1LF_0LA0LF_---1LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 82240110). vm_cast_no_check (eq_refl (Some true)). Qed.

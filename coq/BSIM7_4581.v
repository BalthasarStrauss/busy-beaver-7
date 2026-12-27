(* BSIM7_4581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87502127603 ops=29028908 p=12 *)
Lemma bsim_4581_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LA0LB_0RE1RB_1RF1RC_0LG0RD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29028924). vm_cast_no_check (eq_refl (Some true)). Qed.

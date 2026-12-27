(* BSIM7_9813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123449110069067 ops=43021498 p=12 *)
Lemma bsim_9813_00 : halts (TM_from_str "1RB1LC_1RC0RD_0LA1RB_1RE1RD_0LA0RF_1LE1RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43021514). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_3362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38117683583720 ops=38527539 p=12 *)
Lemma bsim_3362_00 : halts (TM_from_str "1RB1LE_1RC0LA_0RD1RG_1LE1RE_1RF0LA_---0RG_1LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38527555). vm_cast_no_check (eq_refl (Some true)). Qed.

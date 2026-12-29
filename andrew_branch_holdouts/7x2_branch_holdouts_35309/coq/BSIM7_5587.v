(* BSIM7_5587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060058327 ops=88783915 p=9 *)
Lemma bsim_5587_00 : halts (TM_from_str "1RB1LC_0LA0RE_1RD1RG_1LA1LD_1RG0RF_1LA1RF_---0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783931). vm_cast_no_check (eq_refl (Some true)). Qed.

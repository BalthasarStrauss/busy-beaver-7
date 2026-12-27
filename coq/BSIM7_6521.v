(* BSIM7_6521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34618440817779 ops=24575358 p=8 *)
Lemma bsim_6521_00 : halts (TM_from_str "1RB1LD_1RC0RF_0LA1RF_1LE0LD_0RB0LC_1RB1RG_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24575374). vm_cast_no_check (eq_refl (Some true)). Qed.

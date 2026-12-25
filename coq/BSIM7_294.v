(* BSIM7_294.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 294) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=205306545412 ops=78326261 p=12 *)
Lemma bsim_294_00 : halts (TM_from_str "1RB1LF_1RC1RB_1LD0LA_1LF1RE_1LG0RD_1LA1LD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78326277). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=897219315663360 ops=96816779 p=12 *)
Lemma bsim_294_01 : halts (TM_from_str "1RB0RE_1RC0RF_1LD0LA_1LE0LD_1RA0LD_0RD1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96816795). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_14629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2101608130221 ops=25527200 p=4 *)
Lemma bsim_14629_00 : halts (TM_from_str "1RB1RF_1LC0RB_1RF0LD_0LE0LA_1LF1LD_0RA1LG_---0LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25527216). vm_cast_no_check (eq_refl (Some true)). Qed.

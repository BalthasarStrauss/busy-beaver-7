(* BSIM7_18366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6266159802243 ops=22935996 p=6 *)
Lemma bsim_18366_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LD0LB_0LE0LG_1LA1RG_0RA1RF_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22936012). vm_cast_no_check (eq_refl (Some true)). Qed.

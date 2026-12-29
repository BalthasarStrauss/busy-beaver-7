(* BSIM7_11793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47495599998389 ops=24160897 p=12 *)
Lemma bsim_11793_00 : halts (TM_from_str "1RB1LB_0LC0LF_1RD1RC_1LE0RF_0LA1LD_1LG0LD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24160913). vm_cast_no_check (eq_refl (Some true)). Qed.

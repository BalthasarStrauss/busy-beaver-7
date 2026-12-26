(* BSIM7_1583.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610633012 ops=24826835 p=12 *)
Lemma bsim_1583_00 : halts (TM_from_str "1RB0LD_0LC0RA_1LF0LD_1LE0LF_1LB0RF_1RE1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.

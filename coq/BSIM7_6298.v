(* BSIM7_6298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79799560887 ops=25756746 p=8 *)
Lemma bsim_6298_00 : halts (TM_from_str "1RB0LA_1LC0RB_1RE1LD_1LA1LF_1RB1RD_0LG0RF_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25756762). vm_cast_no_check (eq_refl (Some true)). Qed.

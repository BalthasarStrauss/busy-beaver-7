(* BSIM7_7606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12771649511 ops=396450123 p=12 *)
Lemma bsim_7606_00 : halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0RE0LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 396450139). vm_cast_no_check (eq_refl (Some true)). Qed.

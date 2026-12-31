(* BSIM7_16245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16680128488822 ops=21064008 p=12 *)
Lemma bsim_16245_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD0LB_1RA1LF_0LD0RD_1LE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21064024). vm_cast_no_check (eq_refl (Some true)). Qed.

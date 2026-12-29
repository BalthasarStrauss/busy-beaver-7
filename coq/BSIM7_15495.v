(* BSIM7_15495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191682384975 ops=26067250 p=6 *)
Lemma bsim_15495_00 : halts (TM_from_str "1RB0RA_0LC0RB_1LE0RD_1LB0LG_1LF1LB_1RA1LD_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26067266). vm_cast_no_check (eq_refl (Some true)). Qed.

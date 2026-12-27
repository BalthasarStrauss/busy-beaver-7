(* BSIM7_9977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=883569722707 ops=43666566 p=6 *)
Lemma bsim_9977_00 : halts (TM_from_str "1RB0LB_1LC0RF_0LE1LD_1LE1LG_1LA0RD_0LG1RA_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43666582). vm_cast_no_check (eq_refl (Some true)). Qed.

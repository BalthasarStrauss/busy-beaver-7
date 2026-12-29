(* BSIM7_718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19638939423 ops=26196028 p=10 *)
Lemma bsim_718_00 : halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_0RG0LB_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26196044). vm_cast_no_check (eq_refl (Some true)). Qed.

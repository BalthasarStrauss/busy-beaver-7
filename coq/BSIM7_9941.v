(* BSIM7_9941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18204175000959 ops=43466105 p=12 *)
Lemma bsim_9941_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RD0LD_1LE0RF_0LB0LG_1RD1RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43466121). vm_cast_no_check (eq_refl (Some true)). Qed.

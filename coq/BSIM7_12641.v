(* BSIM7_12641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76804221142 ops=23619544 p=12 *)
Lemma bsim_12641_00 : halts (TM_from_str "1RB0RC_1LC1RA_1RD1LD_0LE1RF_1LC1LA_1RA0RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23619560). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_6039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121372484173 ops=37190750 p=10 *)
Lemma bsim_6039_00 : halts (TM_from_str "1RB0LF_1RC0RA_0LD1RG_1RF1LE_1RB1LD_1LC1RA_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37190766). vm_cast_no_check (eq_refl (Some true)). Qed.

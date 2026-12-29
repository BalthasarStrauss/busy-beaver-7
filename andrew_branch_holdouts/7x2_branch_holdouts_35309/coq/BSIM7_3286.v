(* BSIM7_3286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29440090539 ops=28824374 p=12 *)
Lemma bsim_3286_00 : halts (TM_from_str "1RB0RG_1RC1RF_1RD0RE_0LE0LB_---0LF_1RA1LF_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28824390). vm_cast_no_check (eq_refl (Some true)). Qed.

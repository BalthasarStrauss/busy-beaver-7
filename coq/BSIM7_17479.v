(* BSIM7_17479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46208553725 ops=22920223 p=12 *)
Lemma bsim_17479_00 : halts (TM_from_str "1RB1RC_0LC0RA_---1RD_0LE1LD_1RA1LF_1RG0RD_1LD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22920239). vm_cast_no_check (eq_refl (Some true)). Qed.

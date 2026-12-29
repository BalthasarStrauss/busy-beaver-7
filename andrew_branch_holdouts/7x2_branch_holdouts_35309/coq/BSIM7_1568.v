(* BSIM7_1568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=499742562038 ops=3080820 p=12 *)
Lemma bsim_1568_00 : halts (TM_from_str "1RB0LF_1RC0RG_1RD---_1LE1LD_0RA0LD_1RF0RE_1LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3080836). vm_cast_no_check (eq_refl (Some true)). Qed.

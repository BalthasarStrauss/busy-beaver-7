(* BSIM7_9221.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176560652760401 ops=41435374 p=12 *)
Lemma bsim_9221_00 : halts (TM_from_str "1RB0LC_1LC1RE_1LD1RC_1LE1LD_0RF0LG_---1LA_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41435390). vm_cast_no_check (eq_refl (Some true)). Qed.

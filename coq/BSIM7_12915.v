(* BSIM7_12915.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1331456736415 ops=40270304 p=9 *)
Lemma bsim_12915_00 : halts (TM_from_str "1RB0RA_1RC1RA_1LD0LG_1LF0RE_0LC0LD_1LA1LE_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 40270320). vm_cast_no_check (eq_refl (Some true)). Qed.

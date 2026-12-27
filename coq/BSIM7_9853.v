(* BSIM7_9853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214921288301419 ops=43129900 p=6 *)
Lemma bsim_9853_00 : halts (TM_from_str "1RB0LG_1RC0RF_1RD1RE_0LC---_1LF0RA_0RE1LA_1LD1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43129916). vm_cast_no_check (eq_refl (Some true)). Qed.

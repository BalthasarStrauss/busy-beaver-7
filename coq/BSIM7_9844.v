(* BSIM7_9844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116073117824 ops=43107487 p=12 *)
Lemma bsim_9844_00 : halts (TM_from_str "1RB0RF_1LC1RA_1RD1LC_---0RE_1RD1LF_0LG1LF_1LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43107503). vm_cast_no_check (eq_refl (Some true)). Qed.

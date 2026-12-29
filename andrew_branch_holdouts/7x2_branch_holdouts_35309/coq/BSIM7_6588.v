(* BSIM7_6588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=235685778298 ops=127256620 p=12 *)
Lemma bsim_6588_00 : halts (TM_from_str "1RB0RE_1LC1RB_0LF0LD_1RE1LD_1RA0RB_0LG1LB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 127256636). vm_cast_no_check (eq_refl (Some true)). Qed.

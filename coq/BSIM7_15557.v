(* BSIM7_15557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94471431996152 ops=22354792 p=12 *)
Lemma bsim_15557_00 : halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_---1LA_1LF1RE_1LG1LC_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22354808). vm_cast_no_check (eq_refl (Some true)). Qed.

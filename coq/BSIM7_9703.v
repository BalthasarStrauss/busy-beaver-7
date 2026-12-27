(* BSIM7_9703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80418739239484 ops=37427755 p=12 *)
Lemma bsim_9703_00 : halts (TM_from_str "1RB---_1LC1RE_1LG1LD_1RB0LF_0RA0LF_1LB0LC_0LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37427771). vm_cast_no_check (eq_refl (Some true)). Qed.

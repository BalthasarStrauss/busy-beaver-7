(* BSIM7_9936.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9936) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145723548672 ops=43428264 p=12 *)
Lemma bsim_9936_00 : halts (TM_from_str "1RB0LF_1LC0LE_0LD1LC_1RA0RC_1RG1RD_1LE1LA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43428280). vm_cast_no_check (eq_refl (Some true)). Qed.

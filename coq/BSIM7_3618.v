(* BSIM7_3618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139099356472 ops=39693535 p=12 *)
Lemma bsim_3618_00 : halts (TM_from_str "1RB0RE_1LB1RC_0RF1LD_1LG1LA_1LC1LF_0LE1RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39693551). vm_cast_no_check (eq_refl (Some true)). Qed.

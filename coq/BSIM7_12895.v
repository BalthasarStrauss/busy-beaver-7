(* BSIM7_12895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464766946702 ops=36265968 p=12 *)
Lemma bsim_12895_00 : halts (TM_from_str "1RB0RA_0RC0RA_0LD---_1LE1LC_1LF0LD_0LG1LD_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36265984). vm_cast_no_check (eq_refl (Some true)). Qed.

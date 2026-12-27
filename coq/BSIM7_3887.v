(* BSIM7_3887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99447448316 ops=34921365 p=10 *)
Lemma bsim_3887_00 : halts (TM_from_str "1RB1RD_1LC1RA_0RC0LD_0RA0LE_---1LF_0LG1LA_1LC0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34921381). vm_cast_no_check (eq_refl (Some true)). Qed.

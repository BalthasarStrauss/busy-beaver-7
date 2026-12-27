(* BSIM7_2034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145619651105 ops=29194090 p=12 *)
Lemma bsim_2034_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LF1RD_1RG0LE_0LC1LB_1LA1LD_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29194106). vm_cast_no_check (eq_refl (Some true)). Qed.

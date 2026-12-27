(* BSIM7_8904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4657652055945 ops=41000056 p=12 *)
Lemma bsim_8904_00 : halts (TM_from_str "1RB1LF_0RC---_0RD0LC_1RE0LG_1RF0RD_1LD0RA_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41000072). vm_cast_no_check (eq_refl (Some true)). Qed.

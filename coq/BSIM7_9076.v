(* BSIM7_9076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31989435273 ops=22052919 p=12 *)
Lemma bsim_9076_00 : halts (TM_from_str "1RB1RD_0LC1RA_1RG0LD_1RA1RE_1LC1LF_0RB0LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22052935). vm_cast_no_check (eq_refl (Some true)). Qed.

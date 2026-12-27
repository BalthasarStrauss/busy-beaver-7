(* BSIM7_4981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28039131963488 ops=21425808 p=12 *)
Lemma bsim_4981_00 : halts (TM_from_str "1RB0LF_1LC0RD_0RF0LD_1RA1RE_1LE0LC_1RG1LA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21425824). vm_cast_no_check (eq_refl (Some true)). Qed.

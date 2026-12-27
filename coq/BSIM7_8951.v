(* BSIM7_8951.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123711581252129 ops=41190654 p=12 *)
Lemma bsim_8951_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LE1LD_0LE1RE_1LF1LG_1LA0LD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41190670). vm_cast_no_check (eq_refl (Some true)). Qed.

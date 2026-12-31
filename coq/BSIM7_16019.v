(* BSIM7_16019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28722348084491 ops=26056493 p=6 *)
Lemma bsim_16019_00 : halts (TM_from_str "1RB0RA_1LC1RA_---1LD_0LE1LF_1LA1LC_0LG0LF_1RB1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26056509). vm_cast_no_check (eq_refl (Some true)). Qed.

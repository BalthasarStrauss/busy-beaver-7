(* BSIM7_16002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13746637281692 ops=24650052 p=12 *)
Lemma bsim_16002_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LC1RD_0RA1RE_1LF---_0LG1LG_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24650068). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_14011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43022384784 ops=23409132 p=12 *)
Lemma bsim_14011_00 : halts (TM_from_str "1RB1RG_1LC1RE_---1LD_1LA1LC_0RA0RF_0LG1LF_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23409148). vm_cast_no_check (eq_refl (Some true)). Qed.

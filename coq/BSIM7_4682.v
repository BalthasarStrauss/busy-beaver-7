(* BSIM7_4682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=296904583279 ops=27303474 p=9 *)
Lemma bsim_4682_00 : halts (TM_from_str "1RB0LF_0RC0LC_1RD1LC_1RE0LD_1LA0RG_1RD0LD_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27303490). vm_cast_no_check (eq_refl (Some true)). Qed.

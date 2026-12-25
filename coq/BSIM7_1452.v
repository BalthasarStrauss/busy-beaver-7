(* BSIM7_1452.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68976918309581 ops=23613367 p=12 *)
Lemma bsim_1452_00 : halts (TM_from_str "1RB0RD_1RC1RE_1LA0LC_0LC1LD_1RF---_0RA0RG_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23613383). vm_cast_no_check (eq_refl (Some true)). Qed.

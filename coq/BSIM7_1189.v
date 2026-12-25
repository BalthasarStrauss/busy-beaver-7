(* BSIM7_1189.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33952495529 ops=20341124 p=6 *)
Lemma bsim_1189_00 : halts (TM_from_str "1RB1LC_1LA0RA_0LD1LB_1LA1LE_1RF1LG_1RA1RE_---0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20341140). vm_cast_no_check (eq_refl (Some true)). Qed.

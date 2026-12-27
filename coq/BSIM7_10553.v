(* BSIM7_10553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26062519592197 ops=22019353 p=12 *)
Lemma bsim_10553_00 : halts (TM_from_str "1RB0LG_0RC1RD_0LD1LE_0RE---_1RF1RE_1LA1RB_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019369). vm_cast_no_check (eq_refl (Some true)). Qed.

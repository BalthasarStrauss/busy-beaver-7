(* BSIM7_2478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23859802126052 ops=17141418 p=12 *)
Lemma bsim_2478_00 : halts (TM_from_str "1RB0LE_1LC0LG_0LD0LC_1RE1RB_1RF0RB_0RA0RE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141434). vm_cast_no_check (eq_refl (Some true)). Qed.

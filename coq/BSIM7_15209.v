(* BSIM7_15209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78491455281033 ops=21299755 p=12 *)
Lemma bsim_15209_00 : halts (TM_from_str "1RB1LD_1RC0LF_0LA0RA_0RE1LE_1LB0RE_0LC1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21299771). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_17897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26202899759778 ops=20487025 p=8 *)
Lemma bsim_17897_00 : halts (TM_from_str "1RB0LE_1LC1RE_0RA1LD_1LB1LA_1RF1LG_0RA---_0RA0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20487041). vm_cast_no_check (eq_refl (Some true)). Qed.

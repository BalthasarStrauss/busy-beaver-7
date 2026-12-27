(* BSIM7_10919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241071124894478 ops=46073796 p=12 *)
Lemma bsim_10919_00 : halts (TM_from_str "1RB1LG_1RC0LE_1LD0RC_0LA1LE_1LC1RF_1LG1LB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46073812). vm_cast_no_check (eq_refl (Some true)). Qed.

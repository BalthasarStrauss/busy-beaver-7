(* BSIM7_5368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11930031221723 ops=22390210 p=12 *)
Lemma bsim_5368_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE---_0LF1LD_1LG1LE_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22390226). vm_cast_no_check (eq_refl (Some true)). Qed.

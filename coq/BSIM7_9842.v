(* BSIM7_9842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=182434311423710 ops=43107063 p=12 *)
Lemma bsim_9842_00 : halts (TM_from_str "1RB1RE_0RC1LD_1RD---_0LA0LD_1RF0RB_0RG0LB_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43107079). vm_cast_no_check (eq_refl (Some true)). Qed.

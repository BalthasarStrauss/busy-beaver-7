(* BSIM7_7327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553095298714 ops=20322167 p=10 *)
Lemma bsim_7327_00 : halts (TM_from_str "1RB0RD_1LC1LG_1RE0LD_1LB0LF_1RF0RF_0RA0RE_0RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322183). vm_cast_no_check (eq_refl (Some true)). Qed.

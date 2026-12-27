(* BSIM7_3585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84647302999870 ops=36761105 p=7 *)
Lemma bsim_3585_00 : halts (TM_from_str "1RB1LB_1LC0LF_1LG1RD_0LA1RE_1LD0RE_1LE1LD_---1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 36761121). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_2560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929927458845 ops=17384115 p=12 *)
Lemma bsim_2560_00 : halts (TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LB1LF_0RA0RE_0LD1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17384131). vm_cast_no_check (eq_refl (Some true)). Qed.

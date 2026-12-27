(* BSIM7_3622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67785791036104 ops=39749799 p=12 *)
Lemma bsim_3622_00 : halts (TM_from_str "1RB1RD_1LC1RE_0RA0LD_0LB1RB_1RF0RG_0RC---_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39749815). vm_cast_no_check (eq_refl (Some true)). Qed.

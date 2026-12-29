(* BSIM7_12234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67785816112888 ops=39749799 p=12 *)
Lemma bsim_12234_00 : halts (TM_from_str "1RB0LG_1LC1RF_0RE0LD_0LB1RB_1RB1RD_1RG0RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39749815). vm_cast_no_check (eq_refl (Some true)). Qed.

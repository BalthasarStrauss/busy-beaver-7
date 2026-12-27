(* BSIM7_3517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=224877039578 ops=26700473 p=6 *)
Lemma bsim_3517_00 : halts (TM_from_str "1RB1RG_0RC1LE_1RD0RE_1LE---_1LG1LF_1RA1LB_0RA0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26700489). vm_cast_no_check (eq_refl (Some true)). Qed.

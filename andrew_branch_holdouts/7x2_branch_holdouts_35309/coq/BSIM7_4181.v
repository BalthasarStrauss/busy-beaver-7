(* BSIM7_4181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746929971 ops=48018730 p=12 *)
Lemma bsim_4181_00 : halts (TM_from_str "1RB---_0RC1LD_1LA0LA_0LF0RE_1LG1RD_1RC1LE_1LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018746). vm_cast_no_check (eq_refl (Some true)). Qed.

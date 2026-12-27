(* BSIM7_3069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=243728506975 ops=36726482 p=12 *)
Lemma bsim_3069_00 : halts (TM_from_str "1RB1LE_0LC0RE_1LA0RD_1LB1LB_1LF0RC_1RF1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36726498). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_18056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43778252669696 ops=21247293 p=12 *)
Lemma bsim_18056_00 : halts (TM_from_str "1RB1LG_0LC1RE_1RB1LD_1LA1LF_0RB0RD_0LB0RE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21247309). vm_cast_no_check (eq_refl (Some true)). Qed.

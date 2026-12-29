(* BSIM7_12893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73904949907230 ops=36054816 p=12 *)
Lemma bsim_12893_00 : halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_1RG0RE_1RF---_0RC1RE_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36054832). vm_cast_no_check (eq_refl (Some true)). Qed.

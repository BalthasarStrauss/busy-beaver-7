(* BSIM7_3339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103917041563735 ops=38245198 p=12 *)
Lemma bsim_3339_00 : halts (TM_from_str "1RB1LF_1LC0RE_1LA0LD_1LC0RC_1RC0RE_0LC1LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38245214). vm_cast_no_check (eq_refl (Some true)). Qed.

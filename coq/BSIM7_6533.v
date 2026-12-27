(* BSIM7_6533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=213756317006844 ops=25767667 p=12 *)
Lemma bsim_6533_00 : halts (TM_from_str "1RB1LF_0RC1RA_0RD1RG_1RE0RA_1LF0LA_0LA1RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25767683). vm_cast_no_check (eq_refl (Some true)). Qed.

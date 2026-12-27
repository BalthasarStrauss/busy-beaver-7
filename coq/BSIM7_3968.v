(* BSIM7_3968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67303077365747 ops=29291568 p=12 *)
Lemma bsim_3968_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1RE0LF_0RA0RC_0RB0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29291584). vm_cast_no_check (eq_refl (Some true)). Qed.

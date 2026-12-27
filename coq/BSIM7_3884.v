(* BSIM7_3884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47170190863553 ops=34688849 p=12 *)
Lemma bsim_3884_00 : halts (TM_from_str "1RB0RE_0LC1RG_1RE0LD_1LC1LD_0RA1RF_1RE0RC_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34688865). vm_cast_no_check (eq_refl (Some true)). Qed.

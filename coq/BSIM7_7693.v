(* BSIM7_7693.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78154866419929 ops=28140225 p=12 *)
Lemma bsim_7693_00 : halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1RE1LD_0LF0RG_1RA1LE_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28140241). vm_cast_no_check (eq_refl (Some true)). Qed.

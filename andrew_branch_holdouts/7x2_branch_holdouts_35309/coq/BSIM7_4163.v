(* BSIM7_4163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89671714342 ops=47007759 p=12 *)
Lemma bsim_4163_00 : halts (TM_from_str "1RB1RE_1LC0RC_0RD1LC_0RF1LE_1RA0LD_1RG---_1LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47007775). vm_cast_no_check (eq_refl (Some true)). Qed.

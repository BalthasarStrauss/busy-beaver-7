(* BSIM7_17473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48101817867554 ops=22375495 p=7 *)
Lemma bsim_17473_00 : halts (TM_from_str "1RB1RC_0RC1RA_1LD0RE_1LE1RB_1RG1LF_1RD0LF_0RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22375511). vm_cast_no_check (eq_refl (Some true)). Qed.

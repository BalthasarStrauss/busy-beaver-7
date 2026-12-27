(* BSIM7_7487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23860730994990 ops=23058387 p=12 *)
Lemma bsim_7487_00 : halts (TM_from_str "1RB1RG_1RC0RA_0RD0LF_1LE1RB_1LC0LF_0LE0LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23058403). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_16356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228698741546404 ops=21529817 p=12 *)
Lemma bsim_16356_00 : halts (TM_from_str "1RB---_1RC1LC_1LD1RE_0LE0RB_0LF0RG_1RA0RD_0RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21529833). vm_cast_no_check (eq_refl (Some true)). Qed.

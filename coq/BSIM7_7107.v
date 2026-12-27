(* BSIM7_7107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95138981098670 ops=23021864 p=12 *)
Lemma bsim_7107_00 : halts (TM_from_str "1RB1RE_0RC0RD_0LD---_1LE0LB_0RG1LF_1RA0LE_1LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23021880). vm_cast_no_check (eq_refl (Some true)). Qed.

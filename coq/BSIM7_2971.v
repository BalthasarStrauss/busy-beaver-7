(* BSIM7_2971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65933793744820 ops=26139982 p=8 *)
Lemma bsim_2971_00 : halts (TM_from_str "1RB1RG_1RC0RD_1LD1RD_0RA0LE_0LD0LF_1LE0RA_0RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26139998). vm_cast_no_check (eq_refl (Some true)). Qed.

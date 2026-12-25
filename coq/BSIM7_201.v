(* BSIM7_201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63653575718 ops=92858046 p=8 *)
Lemma bsim_201_00 : halts (TM_from_str "1RB1LD_1RC0LF_0RD0RF_1LE0LA_1RA0LD_1RB1RG_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 92858062). vm_cast_no_check (eq_refl (Some true)). Qed.

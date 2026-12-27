(* BSIM7_5216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1297860386405 ops=22832017 p=12 *)
Lemma bsim_5216_00 : halts (TM_from_str "1RB1RF_1RC0LF_0RD1RG_1LE0RA_0LB0LB_0LC0LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22832033). vm_cast_no_check (eq_refl (Some true)). Qed.

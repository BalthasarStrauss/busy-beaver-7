(* BSIM7_12680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125708480774874 ops=28472532 p=12 *)
Lemma bsim_12680_00 : halts (TM_from_str "1RB1RD_0LC0LF_1RE1LD_1LE0RD_0RA1LB_0LB0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28472548). vm_cast_no_check (eq_refl (Some true)). Qed.

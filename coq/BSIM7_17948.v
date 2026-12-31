(* BSIM7_17948.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58479160042618 ops=22316071 p=12 *)
Lemma bsim_17948_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RF0RB_0RA1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22316087). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_3565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=221090223746214 ops=33605831 p=12 *)
Lemma bsim_3565_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LD0RE_0LE0RB_1RA1LF_0RF1LD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605847). vm_cast_no_check (eq_refl (Some true)). Qed.

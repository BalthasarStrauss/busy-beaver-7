(* BSIM7_16566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19370080413531 ops=21412588 p=12 *)
Lemma bsim_16566_00 : halts (TM_from_str "1RB0RG_1LC1RE_0LF1LD_1LE0RG_1LB0LC_1LG---_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21412604). vm_cast_no_check (eq_refl (Some true)). Qed.

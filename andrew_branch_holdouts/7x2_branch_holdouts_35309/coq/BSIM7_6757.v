(* BSIM7_6757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=10351333069 ops=196885073 p=11 *)
Lemma bsim_6757_00 : ~ halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_0LE0RE_1RA1LD_0RD1LF_1RD---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 196885089). vm_cast_no_check (eq_refl (Some false)). Qed.

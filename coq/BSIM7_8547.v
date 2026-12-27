(* BSIM7_8547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20973642989552 ops=23058670 p=8 *)
Lemma bsim_8547_00 : halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_0LC1LD_1RA1RF_0LG1RA_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058686). vm_cast_no_check (eq_refl (Some true)). Qed.

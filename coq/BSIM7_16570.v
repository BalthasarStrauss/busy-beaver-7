(* BSIM7_16570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6281765840992 ops=21852341 p=8 *)
Lemma bsim_16570_00 : halts (TM_from_str "1RB---_1LC1RE_1RB1LD_1LC0LC_0RA1RF_1RD0RG_1RE1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21852357). vm_cast_no_check (eq_refl (Some true)). Qed.

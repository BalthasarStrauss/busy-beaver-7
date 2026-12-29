(* BSIM7_11921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113677299412378 ops=35306140 p=4 *)
Lemma bsim_11921_00 : halts (TM_from_str "1RB0RE_1LC0RD_1RG1LD_1RA0LC_1RF1LF_1RD0LE_0RC---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35306156). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_5649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23721033770714 ops=35531529 p=8 *)
Lemma bsim_5649_00 : halts (TM_from_str "1RB1RE_0RC0RG_1LC1RD_1RA0LE_1RF0LD_0RG1RD_1RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35531545). vm_cast_no_check (eq_refl (Some true)). Qed.

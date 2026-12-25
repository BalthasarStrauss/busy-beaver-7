(* BSIM7_1201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17696852253594 ops=21123609 p=4 *)
Lemma bsim_1201_00 : halts (TM_from_str "1RB0RF_1LC1RA_1RD1LD_1RE0LC_0RG0LB_1RE0RE_0RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 21123625). vm_cast_no_check (eq_refl (Some true)). Qed.

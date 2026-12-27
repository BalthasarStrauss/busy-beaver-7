(* BSIM7_8849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=426771988625395 ops=40775093 p=12 *)
Lemma bsim_8849_00 : halts (TM_from_str "1RB0LB_1LC1RG_1RF1LD_1LE0LC_0RA0LE_---1LG_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40775109). vm_cast_no_check (eq_refl (Some true)). Qed.

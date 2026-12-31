(* BSIM7_15686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97844899875917 ops=27096993 p=10 *)
Lemma bsim_15686_00 : halts (TM_from_str "1RB0RE_0LC1RG_0LE1LD_1LB1LE_1RF0LE_1RA0RD_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27097009). vm_cast_no_check (eq_refl (Some true)). Qed.

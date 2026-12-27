(* BSIM7_8339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7071241680706 ops=39130049 p=8 *)
Lemma bsim_8339_00 : halts (TM_from_str "1RB1RE_0RC1RB_1LD1RF_1LE0LB_0RB0LD_1RG0RA_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39130065). vm_cast_no_check (eq_refl (Some true)). Qed.

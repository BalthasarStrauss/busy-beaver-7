(* BSIM7_18596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39026087178 ops=23774853 p=12 *)
Lemma bsim_18596_00 : halts (TM_from_str "1RB1LG_1LC1LG_0RE1LD_1LC0RA_---1RF_1RE1RG_0LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23774869). vm_cast_no_check (eq_refl (Some true)). Qed.

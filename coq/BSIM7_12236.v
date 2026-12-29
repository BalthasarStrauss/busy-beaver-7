(* BSIM7_12236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1055531171055011 ops=39879180 p=12 *)
Lemma bsim_12236_00 : halts (TM_from_str "1RB---_1LC0RA_1RG0LD_1LE1LC_1RF1RE_0RG1RB_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39879196). vm_cast_no_check (eq_refl (Some true)). Qed.

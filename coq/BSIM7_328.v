(* BSIM7_328.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=296241104337 ops=86407225 p=12 *)
Lemma bsim_328_00 : halts (TM_from_str "1RB0RB_1LC1LG_0LD1RD_1RE1LD_---0RF_0RA0LG_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86407241). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1346707921269765 ops=98485698 p=12 *)
Lemma bsim_328_01 : halts (TM_from_str "1RB---_0RC1RF_1LD0LA_1LE1LB_1LG0RB_0RA0RB_0RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 98485714). vm_cast_no_check (eq_refl (Some true)). Qed.

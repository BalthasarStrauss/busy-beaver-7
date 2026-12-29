(* BSIM7_316.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16291236842 ops=622775 p=12 *)
Lemma bsim_316_00 : halts (TM_from_str "1RB---_1LC1RB_1RE1LD_0LB1LG_0LF0RE_0RC1LD_0LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16291236835 ops=622775 p=12 *)
Lemma bsim_316_01 : halts (TM_from_str "1RB---_1LC1RB_1RE1LD_0LB1LG_0LF0RE_0RC1LD_0LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16291586389 ops=622775 p=12 *)
Lemma bsim_316_02 : halts (TM_from_str "1RB---_1LC1RB_1RE1LD_0LB1LG_0LF0RE_0RC1LF_0LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

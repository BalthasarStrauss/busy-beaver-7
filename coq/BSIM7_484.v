(* BSIM7_484.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157077892541 ops=29880391 p=12 *)
Lemma bsim_484_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA1LD_1LC0RE_0LC1RE_1RG1RF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29880407). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50473216176 ops=88632843 p=4 *)
Lemma bsim_484_01 : halts (TM_from_str "1RB0RA_0RC---_1LD0LA_0RE1RG_1LF1RD_0LG0LF_0LA0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 88632859). vm_cast_no_check (eq_refl (Some true)). Qed.

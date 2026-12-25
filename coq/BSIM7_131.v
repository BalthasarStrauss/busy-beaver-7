(* BSIM7_131.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122177678289835 ops=21109846 p=12 *)
Lemma bsim_131_00 : halts (TM_from_str "1RB1LG_1RC---_0LD0LA_1RF0RE_1RD0RE_0LC1LF_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21109862). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44410442683866 ops=21462937 p=12 *)
Lemma bsim_131_01 : halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_1LC1RF_1LA---_1RB0RB_1RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21462953). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58479116783738 ops=21972738 p=12 *)
Lemma bsim_131_02 : halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RF0RC_0RB1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21972754). vm_cast_no_check (eq_refl (Some true)). Qed.

(* SBC7_5643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5643_00 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LD0LB_1RC0RG_0LF1RG_0RA0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1RD0RB_1LC0LG_0RF1LG_0LA0RC_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_5643_01 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1LA---_0RC1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5643_02 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1LA1RF_0RC0RD_1RE0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_5643_03 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RB---_0RC1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_5643_04 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RB---_0RC1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5643_05 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC0RF_0RG0LD_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5643_06 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC0RF_0RG1LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5643_07 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC0RF_1RG0RA_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5643_08 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC0RF_1RG0RD_1RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5643_09 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC0RF_1RG0RG_1RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5643_10 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC0RF_1RG1LC_0LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5643_11 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC0RF_1RG1LC_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5643_12 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC0RF_1RG1LC_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_5643_13 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC0RF_1RG1LC_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5643_14 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE---_0RC1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

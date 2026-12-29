(* SBC7_2266.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2266) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2266_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RE0LD_1LC1RF_0LC0RA_0RG---_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0000 d1a=001 *)
Lemma sbc7_2266_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD0LC_1LE1LB_1LF0RG_1RD1RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD0RC_1RE1RB_1RF0LG_1LD1LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;0;0;0] [1;0;1;0] [0;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_2266_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD0LC_1RE0LB_1RF---_0RG0RD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_2266_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD0RC_1LA0RA_0RF---_1LE1RG_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_2266_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD0RC_1LA0RA_0RF---_1RG0LC_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_2266_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD0RC_1LA0RA_0RF---_1RG0LC_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_2266_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD0RC_1LA0RA_0RF---_1RG1RD_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_2266_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD0RC_1LA0RA_0RF---_1RG1RG_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2266_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LB_0RE1LG_1LF0RE_1RF0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RB_0LE1RG_1RF0LE_1LF0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2266_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1RC_1LE0RB_1RB1LF_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1LC_1RE0LB_1LB1RF_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2266_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1RD_1LE0RB_1RB1LF_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1LD_1RE0LB_1LB1RF_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2266_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1RD_1LE0RB_1RB1LF_0LG---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1LD_1RE0LB_1LB1RF_0RG---_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2266_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE0LD_1LB0LF_0RA1RA_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE0RD_1RB0RF_0LA1LA_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2266_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE0LD_1LB0LF_0RA1RA_1RG0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE0RD_1RB0RF_0LA1LA_1LG0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2266_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LE0LD_1LB0LF_0RA1RF_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RE0RD_1RB0RF_0LA1LF_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7_20231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20231_00 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LF0RA_0RG0RF_0LE0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20231_01 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RF1LD_0LE0LF_1LF0RC_1LB1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LF1RD_0RE0RF_1RF0LC_1RB1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20231_02 : ~halts (TM_from_str "1RB1RE_1LC0LC_0LD0RB_1RE1LF_0RF---_0LG0RA_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RC_0RD0LB_1LE1RF_0LF---_0RG0LA_0LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20231_03 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RA1LD_1LB0RA_1RD0RF_0RG1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20231_04 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RA1LD_1LB0RA_1RD0RF_1RG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20231_05 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RA1LD_1LB0RA_1RD0RF_1RG1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20231_06 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_0LG0RA_0RB0RF_1RA0RD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20231_07 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LC_1RA1LB_1RB1RF_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20231_08 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RD1LD_1RA0LF_0RC0LC_1LG0LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20231_09 : ~halts (TM_from_str "1RB1RE_1LC0LE_0LD0LB_1RA1RB_0RG0RF_0RD1LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20231_10 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RF1LD_0RB1LG_0LD0RB_0RA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RE_0LF1RD_0LB1RG_0RD0LB_0LA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20231_11 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LA1LD_0LB0LG_0RD0RF_1RE1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RE_1RA1RD_0RB0RG_0LD0LF_1LE1RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20231_12 : ~halts (TM_from_str "1RB1RE_1LC0LF_---0LD_1LE1LA_1LF1LB_1LG1RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_---0RD_1RE1RA_1RF1RB_1RG1LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_20231_13 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0LD_1LE0LD_1RB0RF_1RC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0RD_1RE0RD_1LB0LF_1LC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20231_14 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0LD_1LE0LG_1LF1LB_1LC1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0RD_1RE0RG_1RF1RB_1RC1LC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

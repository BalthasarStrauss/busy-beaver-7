(* SBC7_17359.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17359) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17359_00 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RG_1LF0LG_1LG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LG_1RF0RG_1RG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17359_01 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RA0LD_1LE---_1LF1RF_0LC1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0LA0RD_1RE---_1RF1LF_0RC1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17359_02 : ~halts (TM_from_str "1RB0LB_0LC---_1LE1RD_1LA0RG_1LF0LA_0RC0RC_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RE1LD_1RA0LG_1RF0RA_0LC0LC_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17359_03 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_0RG1LE_0LF---_1LA1LA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LD_1RD1LC_0LG1RE_0RF---_1RA1RA_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_17359_04 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LF1LD_0LE---_1LA0LG_1RE1LD_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RF1RD_0RE---_1RA0RG_1LE1RD_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17359_05 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE0LD_1RC---_1LF1LB_0RF1LA_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE0RD_1LC---_1RF1RB_0LF1RA_0LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17359_06 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RC0LD_1LA1LG_1LC0RF_1RE1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_0LC0RD_1RA1RG_1RC0LF_1LE1LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17359_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_1LB1RA_0LA0LG_0RA1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD1LF_1RB1LA_0RA0RG_0LA1RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17359_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LD0LD_1RE1LF_0RB1LB_1LG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RD0RD_1LE1RF_0LB1RB_1RG1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17359_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE---_0LB1LG_1RB1RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_1RE---_0RB1RG_1LB1LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17359_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LG0LD_1RE0LE_1LF---_1LC0LE_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RG0RD_1LE0RE_1RF---_1RC0RE_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17359_11 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_1RB1LG_0RE0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_1LB1RG_0LE0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17359_12 : ~halts (TM_from_str "1RB0LB_1RC---_0RD1LF_0LE1RG_1LC1LA_0LG1RE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_0LD1RF_0RE1LG_1RC1RA_0RG1LE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17359_13 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RA_0RA0LE_0LD0LF_1LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1RD0LA_0LA0RE_0RD0RF_1RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_17359_14 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD---_0RF1LE_1LA1LF_1RG1RB_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD---_0LF1RE_1RA1RF_1LG1LB_1RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

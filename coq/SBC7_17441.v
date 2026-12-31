(* SBC7_17441.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17441) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17441_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LA1LF_1RB0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_1RE0RA_1RA1RF_1LB0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17441_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RE1RB_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LE1LB_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17441_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_0LF0LE_1LD1LD_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_0RF0RE_1RD1RD_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17441_03 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD0LC_1LE1RB_0LF0LC_0LB0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD0RC_1RE1LB_0RF0RC_0RB0RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17441_04 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD1RA_1LE1RB_0LF0LE_0LB0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD1LA_1RE1LB_0RF0RE_0RB0RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17441_05 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RD_0RF0LE_0RB---_1LC1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LD_0LF0RE_0LB---_1RC1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17441_06 : ~halts (TM_from_str "1RB1LD_1RC1RC_0RD0RB_1LE1LF_1LA0LG_1RC---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LC_0LD0LB_1RE1RF_1RA0RG_1LC---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_17441_07 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_1RC1LF_0LF0LB_0RF1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA0LD_1LC1RF_0RF0RB_0LF1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17441_08 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LB_1RC1RD_1RB1LF_0RC0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA1RB_1LC1LD_1LB1RF_0LC0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_17441_09 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0LB_0LA1RG_0RF0LG_1RG1LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD0RB_0RA1LG_0LF0RG_1LG1RF_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17441_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0LB_0LF0RG_0RC0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0RB_0RF0LG_0LC0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17441_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RG_0LF0LB_1RC0LD_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LG_0RF0RB_1LC0RD_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17441_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RG_0LF0LB_1RC0LD_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LG_0RF0RB_1LC0RD_0LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17441_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RG_1LF1LB_0LC0LD_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LG_1RF1RB_0RC0RD_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17441_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0LB_0RG0LD_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0RB_0LG0RD_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

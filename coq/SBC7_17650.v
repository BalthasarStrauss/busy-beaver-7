(* SBC7_17650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17650_00 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LB1LD_0LE1LE_0LA0RF_0LC1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_1RB1RD_0RE1RE_0RA0LF_0RC1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17650_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LB_0LF0LE_0LA1LD_0LG0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RB_0RF0RE_0RA1RD_0RG0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17650_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_1LB1LE_---0LF_0RC0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD0LA_1RB1RE_---0RF_0LC0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17650_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LG_1LA1LE_0RG0LF_0LC---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD1RG_1RA1RE_0LG0RF_0RC---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17650_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LG_1LA1LE_0RG1LF_1RA---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD1RG_1RA1RE_0LG1RF_1LA---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17650_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1LF_1LE1RB_1LC---_0LA0LG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0LD1RF_1RE1LB_1RC---_0RA0RG_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=101 *)
Lemma sbc7_17650_06 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0RE_0LB0LE_1RA1LC_1LG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_1RD0LE_0RB0RE_1LA1RC_1RG1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [1] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17650_07 : ~halts (TM_from_str "1RB0LC_1RC1RC_1LD0RF_1LE0LD_0LA0LG_1RB0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LC_1RD0LF_1RE0RD_0RA0RG_1LB0LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17650_08 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD0LA_0LE0RA_1LC1LF_---0LG_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_1LD0RA_0RE0LA_1RC1RF_---0RG_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17650_09 : ~halts (TM_from_str "1RB0LD_0LC0LC_0LF0RD_1RE1LB_1LC0RA_1LD1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RC_0RF0LD_1LE1RB_1RC0LA_1RD1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17650_10 : ~halts (TM_from_str "1RB0LD_0LC0RD_0LD1LC_1LE1RF_1LA0LE_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_0RD1RC_1RE1LF_1RA0RE_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17650_11 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1RE0LB_1RF---_1LC0RG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1LE0RB_1LF---_1RC0LG_1LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17650_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1RD_1LE1LG_0RF1LA_1LF1LA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_---1LD_1RE1RG_0LF1RA_1RF1RA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17650_13 : ~halts (TM_from_str "1RB0LD_0LC0RG_---1RD_0LE1LB_1LA1LF_1RC1LA_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_---1LD_0RE1RB_1RA1RF_1LC1RA_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17650_14 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LF1RD_0LE1LB_1LA0RC_1LE---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_0RF1LD_0RE1RB_1RA0LC_1RE---_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

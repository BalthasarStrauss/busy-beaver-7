(* SBC7_17833.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17833) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17833_00 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD1LG_1LA0RA_1LF1LG_0LA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD1RG_1RA0LA_1RF1RG_0RA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_17833_01 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD0RF_0LA1LG_1RA1LC_0LE0RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD0LF_0RA1RG_1LA1RC_0RE0LF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17833_02 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RD_0RA1RE_0LF---_0LA1LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LD_0LA1LE_0RF---_0RA1RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17833_03 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_0LA0LB_1LD1LC_1RB1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LF_0RA0RB_1RD1RC_1LB1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F B C [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17833_04 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LA1RG_0LA1RC_1LB1LF_1RC---_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RA1LG_0RA1LC_1RB1RF_1LC---_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17833_05 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LG_1RA1LC_0LE0RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RG_1LA1RC_0RE0LF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [0;1;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17833_06 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1LF_0LA1RF_0LB1LC_0RD0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1RF_0RA1LF_0RB1RC_0LD0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17833_07 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA0LB_1RC0RA_0LG1RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA0RB_1LC0LA_0RG1LB_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17833_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LG_1LE0LF_0RA0LC_0LE1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RG_1RE0RF_0LA0RC_0RE1LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17833_09 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD0LG_0LA0LD_1RF1LC_1RB1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD0RG_0RA0RD_1LF1RC_1LB1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17833_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD0LG_1LA0LD_1RF1LC_1RB1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD0RG_1RA0RD_1LF1RC_1LB1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17833_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0LG_1RF1LC_1RB1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0RG_1LF1RC_1LB1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17833_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LF_1LD1LG_0LA0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RF_1RD1RG_0RA0LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17833_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LF_1LD1LG_0LA1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RF_1RD1RG_0RA1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17833_14 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA1LG_1LF1LD_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA1RG_1RF1RD_0RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

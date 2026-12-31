(* SBC7_17721.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17721) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17721_00 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LG1RA_1LB0RE_1RF---_1LA1RB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RG1LA_1RB0LE_1LF---_1RA1LB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17721_01 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LG1RA_1LB0RE_1RF0LE_1LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RG1LA_1RB0LE_1LF0RE_1RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17721_02 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LG1RD_1LB0LE_1LA0RF_1RE1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RG1LD_1RB0RE_1RA0LF_1LE1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17721_03 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB1LF_1RF0RE_1LC0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB1RF_1LF0LE_1RC0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17721_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RF0RD_0RE0RE_1LB1LA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LF0LD_0LE0LE_1RB1RA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17721_05 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RF1LA_0LF0RE_1LB1RB_1RE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0LF1RA_0RF0LE_1RB1LB_1LE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17721_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_---0LD_1LE1LG_0RF1LA_1LF1LA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---0RD_1RE1RG_0LF1RA_1RF1RA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17721_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LE1LF_1RB1LA_1LG0RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RE1RF_1LB1RA_1RG0LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_17721_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA1LD_0LC0RG_1LD0RF_0RE---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1LA1RD_0RC0LG_1RD0LF_0LE---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [0] [0;1;1] [0] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17721_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RB1LD_1LB1LF_1RB1RE_1LA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1LB1RD_1RB1RF_1LB1LE_1RA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17721_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LB_0LE0LC_1LA0LC_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RB_0RE0RC_1RA0RC_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17721_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LB_1LE0LC_1LA0RA_---0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RB_1RE0RC_1RA0LA_---0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17721_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LD_0LE0LC_1LA1LC_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RD_0RE0RC_1RA1RC_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17721_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RG1LD_1LE1LB_1LA0RA_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LG1RD_1RE1RB_1RA0LA_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17721_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE1LB_1LA0LG_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE1RB_1RA0RG_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

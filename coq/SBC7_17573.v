(* SBC7_17573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17573_00 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LA_0RD0LE_1RF0LB_1LE0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RE1RA_0LD0RE_1LF0RB_1RE0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17573_01 : ~halts (TM_from_str "1RB---_1LC0LE_1LF0RD_0LA1RE_1RC1LG_1LG0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1RF0LD_0RA1LE_1LC1RG_1RG0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17573_02 : ~halts (TM_from_str "1RB---_1LC0LE_1RE1RD_1LE0RC_0RF1LG_0LD1RB_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LE1LD_1RE0LC_0LF1RG_0RD1LB_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17573_03 : ~halts (TM_from_str "1RB---_1LC0LE_1RF0LD_1LA1RF_0LB0RC_1LB0RG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LF0RD_1RA1LF_0RB0LC_1RB0LG_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17573_04 : ~halts (TM_from_str "1RB---_1LC0LF_0LA0RD_0RE1RD_1LF1LB_1LG0LG_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA0LD_0LE1LD_1RF1RB_1RG0RG_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17573_05 : ~halts (TM_from_str "1RB---_1LC0LF_0LA0RD_1LE1RD_1LF1RC_1LC1LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA0LD_1RE1LD_1RF1LC_1RC1RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17573_06 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0RD_0RE1RD_1LE1LB_1LG0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LD0LD_0LE1LD_1RE1RB_1RG0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17573_07 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1RE1LG_1LF0RC_0LA1LD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1LE1RG_1RF0LC_0RA1RD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17573_08 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0RD_0RE1RD_1LE1LB_1LB0LG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RA0LD_0LE1LD_1RE1RB_1RB0RG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17573_09 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0RD_0RE1RD_1LE1LB_1LB0LG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RA0LD_0LE1LD_1RE1RB_1RB0RG_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17573_10 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1LD_0LC1LA_0RF0LG_0RB1RE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE1RD_0RC1RA_0LF0RG_0LB1LE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17573_11 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1LD_0LC1LA_0RF0LG_0RB1RE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE1RD_0RC1RA_0LF0RG_0LB1LE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17573_12 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LE0RA_1LF0LG_1LA1RC_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1RE0LA_1RF0RG_1RA1LC_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17573_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LE0RA_1LF0LG_1LG1RC_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1RE0LA_1RF0RG_1RG1LC_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17573_14 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_1LB1RE_1LF0RG_1RB0LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_1RB1LE_1RF0LG_1LB0RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

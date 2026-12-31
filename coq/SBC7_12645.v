(* SBC7_12645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12645_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RE0LD_1LE1LB_1LA1LB_1RB1RG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LE0RD_1RE1RB_1RA1RB_1LB1LG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12645_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RE0LD_1LE1LB_1LA1LB_1RB1RG_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LE0RD_1RE1RB_1RA1RB_1LB1LG_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12645_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RG0LD_1LE1RB_1RB0LB_1RG0RA_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LG0RD_1RE1LB_1LB0RB_1LG0LA_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12645_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_1LD1RA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12645_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RG1LE_0RF1RB_0RG0LC_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12645_05 : ~halts (TM_from_str "1RB---_0LC0RF_1RF1LD_1LE0LC_1LA0RF_1LC0LG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LF1RD_1RE0RC_1RA0LF_1RC0RG_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12645_06 : ~halts (TM_from_str "1RB---_0LC0RF_1RF1RD_1LE1RG_0LC0RF_0RD0LD_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12645_07 : ~halts (TM_from_str "1RB---_0LC0RG_0LE0LD_0LE1LF_0RF1LG_1LA0RD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RE0RD_0RE1RF_0LF1RG_1RA0LD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12645_08 : ~halts (TM_from_str "1RB---_0LC0RG_0LE0LD_0RE---_0RF1LG_1LA0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RE0RD_0LE---_0LF1RG_1RA0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12645_09 : ~halts (TM_from_str "1RB---_0LC0RG_0LG0RD_1LE1RA_0LF1RF_0RC0LD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12645_10 : ~halts (TM_from_str "1RB---_0LC0RG_0RE1RD_1LE1RC_1RF0LD_1LC0RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_12645_11 : ~halts (TM_from_str "1RB---_0LC0RG_0RG1RD_1RE0LG_1RF1RA_1LD1RF_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G E B [0] [1] [1;0;1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12645_12 : ~halts (TM_from_str "1RB---_0LC0RG_1LA1RD_1LE0RC_1RF0LD_0LD0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12645_13 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0RD_0LE1LA_1LF0LE_0RD1LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD0LD_0RE1RA_1RF0RE_0LD1RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12645_14 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1LG_0LA1LF_1LD1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1LC1RG_0RA1RF_1RD1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

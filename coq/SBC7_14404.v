(* SBC7_14404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14404_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB0LD_0RE0LA_1LC0RG_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14404_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB0LD_0RE1LF_1LC0RG_0LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB0RD_0LE1RF_1RC0LG_0RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_14404_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB1LD_0LE0LA_1RA0LF_1RC0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB1RD_0RE0RA_1LA0RF_1LC0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [1;0;1] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;0;1;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14404_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RC1RD_1RA0RE_1LF1RA_0LA---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_14404_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LD_0LE---_1LA1LF_0RG1LD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LD0RD_0RE---_1RA1RF_0LG1RD_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14404_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110001 d1=111001 d1a=111 *)
Lemma sbc7_14404_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE1LD_0LE0LA_1LC0LB_1RA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LE1RD_0RE0RA_1RC0RB_1LA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;1;0] [1] [1;1;0;0;0;1] [1;1;1;0;0;1] [1;1;0;1;1;0] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14404_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE1LD_0RD0LB_1RG0RA_0RE1LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=101000 d1a=101 *)
Lemma sbc7_14404_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RG1LD_0LE---_0LF0LB_1RG0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;1;0;0;0] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14404_09 : ~halts (TM_from_str "1RB0LG_1LC0RG_---0LD_1RE0LA_0RF1LG_0LA1RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14404_10 : ~halts (TM_from_str "1RB0LG_1LC0RG_---0LD_1RE1LF_0RF1LB_0LA1RE_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_---0RD_1LE1RF_0LF1RB_0RA1LE_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14404_11 : ~halts (TM_from_str "1RB0LG_1LC0RG_---0LD_1RE1LF_0RF1LG_0LA1RE_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_---0RD_1LE1RF_0LF1RG_0RA1LE_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14404_12 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LD1RD_1RF1LE_0LA1LB_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0RD1LD_1LF1RE_0RA1RB_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14404_13 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LE0LD_0RE---_1RF1LB_0RB0LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0RE0RD_0LE---_1LF1RB_0LB0RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14404_14 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LE0RD_0LA1LC_1RF1LD_0RB---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0RE0LD_0RA1RC_1LF1RD_0LB---_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

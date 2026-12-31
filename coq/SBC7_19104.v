(* SBC7_19104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19104_00 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_1LB1LB_---0RA_1RA0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19104_01 : ~halts (TM_from_str "1RB0RF_1LC0LE_---0LD_1RD1RA_0LD1LE_1RG0RG_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_19104_02 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD0LD_0LE1RA_1LB1LF_1RA0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD0RD_0RE1LA_1RB1RF_1LA0LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19104_03 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LD_1LE1RA_1LB1LF_1RC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RD_1RE1LA_1RB1RF_1LC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19104_04 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LD_1LE1RA_1LB1LG_1LC0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RD_1RE1LA_1RB1RG_1RC0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19104_05 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LD_1LE1RA_1LB1LG_1LC0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RD_1RE1LA_1RB1RG_1RC0LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19104_06 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LD_1LE1RA_1LB1LG_1RC0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RD_1RE1LA_1RB1RG_1LC0LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19104_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LA1LD_0LB0LG_0RD0RF_1RE1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RA1RD_0RB0RG_0LD0LF_1LE1RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19104_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LE1LD_0LB0LC_0RE1RA_0RG---_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RE1RD_0RB0RC_0LE1LA_0LG---_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19104_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LF1LD_1RE0LC_0LG1RA_0LA0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RF1RD_1LE0RC_0RG1LA_0RA0RE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19104_10 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LG0LD_1LA---_1LA1RF_0RG0LC_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RG0RD_1RA---_1RA1LF_0LG0RC_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=1 *)
Lemma sbc7_19104_11 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_0LE1LA_1LC1LE_0RG0LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_0RE1RA_1RC1RE_0LG0RE_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [0] [1] [1;0;0;1] [1;0;1;0] [0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19104_12 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD0LC_0LE0RA_1RD1LB_1RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19104_13 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RF0LD_1LA0LG_1RA1LC_0RD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19104_14 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LE0RD_1RA0LC_1LD0RB_1RG---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_0RE0LD_1LA0RC_1RD0LB_1LG---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

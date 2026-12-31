(* SBC7_20164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20164_00 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1LD_0LE0RC_0RF1RE_0LB0LD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20164_01 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RC_0RB0LE_1LA1LF_0LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RA0LC_0LB0RE_1RA1RF_0RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20164_02 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RC_0RB0LE_1LA1LF_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RA0LC_0LB0RE_1RA1RF_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20164_03 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LG0RA_0RE0LF_1LF1RE_1LD0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RG0LA_0LE0RF_1RF1LE_1RD0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B A [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_20164_04 : ~halts (TM_from_str "1RB1RD_1LC0LB_0LG0RD_0RF1RE_1RD---_0RB0RG_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_20164_05 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LD_0LE0RF_1LB1LB_0RA1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RD_0RE0LF_1RB1RB_0LA1LG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20164_06 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RE0LD_1LB1RF_0LA0RD_0LF0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_1LE0RD_1RB1LF_0RA0LD_0RF0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20164_07 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RF0LD_0LE0RD_0RB1LG_0RA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RD_0LF0RD_0RE0LD_0LB1RG_0LA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20164_08 : ~halts (TM_from_str "1RB1RD_1LC0LD_1RF0LD_0LE0RD_0RC1LG_0RA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RD_1LF0RD_0RE0LD_0LC1RG_0LA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20164_09 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LD1LC_0LE0LB_1RF1LG_1RA0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_0RD1RC_0RE0RB_1LF1RG_1LA0LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat A D C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20164_10 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LE0LD_1LB0LF_1RA0LG_0RB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_0RE0RD_1RB0RF_1LA0RG_0LB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20164_11 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LG0RA_1LE0RF_0RC1LA_0LE1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_0RG0LA_1RE0LF_0LC1RA_0RE1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20164_12 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LG0RA_1LE0RF_1RB1LA_0LE1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_0RG0LA_1RE0LF_1LB1RA_0RE1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20164_13 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LG0RA_1LE0RF_1RB1LA_0LE1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_0RG0LA_1RE0LF_1LB1RA_0RE1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20164_14 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LG0RA_1LE0RF_1RB1LE_0LE1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_0RG0LA_1RE0LF_1LB1RE_0RE1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

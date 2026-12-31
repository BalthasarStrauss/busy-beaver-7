(* SBC7_14616.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14616) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=010100 d1a=- *)
Lemma sbc7_14616_00 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RD1LA_0RF1LE_1LD0LG_0RA0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LD1RA_0LF1RE_1RD0RG_0LA0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [0;1;1;1;0;0] [0;1;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14616_01 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RE1LA_1RC1LB_0RA1RF_1RG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LE1RA_1LC1RB_0LA1LF_1LG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14616_02 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RG1RD_0LD0LE_1LF0RC_1LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LG1LD_0RD0RE_1RF0LC_1RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14616_03 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RG1RD_0LD0LE_1LF1LG_1LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LG1LD_0RD0RE_1RF1RG_1RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14616_04 : ~halts (TM_from_str "1RB0RC_0LC0LE_0LD0RD_1LE---_0LF0RG_1RA0LA_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14616_05 : ~halts (TM_from_str "1RB0RC_0LC0LF_0RE1LD_1RE0LF_0LA0RF_1RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14616_06 : ~halts (TM_from_str "1RB0RC_0LC0LF_1LD0RD_1LE0LG_1RA0RB_1LC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RF_1RD0LD_1RE0RG_1LA0LB_1RC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14616_07 : ~halts (TM_from_str "1RB0RC_0LC0LF_1LD0RD_1LE1RB_1RA0RB_1LC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RF_1RD0LD_1RE1LB_1LA0LB_1RC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14616_08 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_0RE---_1LB0LF_0RC1LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E A [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14616_09 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_0RE---_1LB1RA_0LG1LF_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14616_10 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_0RE---_1LB1RA_0RC1LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E A [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14616_11 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_0RE1RA_1LA---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14616_12 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_1RE1RA_0LF---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14616_13 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA1RD_1RE0LA_0LB---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14616_14 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA1RD_1RE0LA_0LF---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

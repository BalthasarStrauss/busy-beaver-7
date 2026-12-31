(* SBC7_17655.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17655) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17655_00 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LF0RD_1LB1RE_1LA1RB_0RC---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RF0LD_1RB1LE_1RA1LB_0LC---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17655_01 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LF0RD_1RG1LE_1RF---_1LA0LC_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0RF0LD_1LG1RE_1LF---_1RA0RC_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17655_02 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE0LG_1LA1LG_1RB0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE0RG_1RA1RG_1LB0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17655_03 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE1LG_1LA0RD_1RB1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE1RG_1RA0LD_1LB1LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17655_04 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LC_1RF0RE_1RB1LF_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RC_1LF0LE_1LB1RF_0RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17655_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RG1LD_1LA1LF_1RB1LA_0LB0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0LG1RD_1RA1RF_1LB1RA_0RB0LA_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17655_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA0LD_1LE1LG_1LA0LC_1RB0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RA0RD_1RE1RG_1RA0RC_1LB0LF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17655_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LD_1LE0RC_1LA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RD_1RE0LC_1RA0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17655_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE1LD_1LB1LG_1RF---_1RB1RF_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RE1RD_1RB1RG_1LF---_1LB1LF_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17655_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_0LE0LC_1LA0LE_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF1RD_0RE0RC_1RA0RE_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17655_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_1LE0RA_1LA1LG_1RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF1RD_1RE0LA_1RA1RG_1LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17655_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE1LB_1LA0LG_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE1RB_1RA0RG_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17655_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB1LD_1LE1LB_1LA0RA_---0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB1RD_1RE1RB_1RA0LA_---0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_17655_13 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RD1RC_1LE1LF_1RD0LB_1LD1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0LD1LC_1RE1RF_1LD0RB_1RD1RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_17655_14 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LA1LD_0LE1RF_1RF1LB_0RA---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RA1RD_0RE1LF_1LF1RB_0LA---_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B D [0] [1] [0;1] [1] [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7_18706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18706_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RF1LD_1LE0LG_0LB0LD_0RB0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LF1RD_1RE0RG_0RB0RD_0LB0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18706_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RF1LD_1LE1LG_0LB0LD_0RB0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LF1RD_1RE1RG_0RB0RD_0LB0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18706_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_0LB1RB_1LD1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_0RB1LB_1RD1LE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18706_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_0RA1RB_1LD0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_0LA1LB_1RD0RC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18706_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_0RB1RB_1LD1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_0LB1LB_1RD1RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18706_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_1LB1RB_1LD1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_1RB1LB_1RD1RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18706_06 : ~halts (TM_from_str "1RB0LF_1LC0RC_---0LD_0LE1RF_1RE1RF_1LC0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18706_07 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LG0RD_0LG1LE_1RA---_0RB0LD_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_0RG0LD_0RG1RE_1LA---_0LB0RD_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18706_08 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LG1LD_0RD1RE_0RB0LA_0LG---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_0RG1RD_0LD1LE_0LB0RA_0RG---_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18706_09 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RA0RD_0LE1LD_0LB0LA_1RF1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18706_10 : ~halts (TM_from_str "1RB0LF_1LC0RC_1LE1RD_1RA0RC_1LA0LD_0RB0LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18706_11 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RA0LD_0LE0LD_1RF1RB_0RG0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18706_12 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD0LD_0LE0RG_0RF0RE_0LB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18706_13 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RG0LD_0LE0RC_1RF---_1LA0LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18706_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1RB_1RE0LC_1LA0RF_1RD1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

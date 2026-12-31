(* SBC7_14416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_00 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RG0LD_1RA0LA_---0RF_0RG1RC_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_01 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LB0LD_1RE1RC_0RF---_0LA0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0RB0RD_1LE1LC_0LF---_0RA0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_02 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LB0LD_1RE1RC_0RF---_0LA1RA_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0RB0RD_1LE1LC_0LF---_0RA1LA_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_03 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LA0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_04 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_05 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_06 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LE0RD_0LA1LC_1RA1LD_0LE0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0RE0LD_0RA1RC_1LA1RD_0RE0LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_07 : ~halts (TM_from_str "1RB0LG_1LC1LF_0RD1RD_0LB1RE_0RF0LA_1LD0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0LD1LD_0RB1LE_0LF0RA_1RD0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_08 : ~halts (TM_from_str "1RB0LG_1LC1LF_0RE0LD_1RC1LE_0LA1LA_0LD0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_0LE0RD_1LC1RE_0RA1RA_0RD0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14416_09 : ~halts (TM_from_str "1RB0LG_1LC1LF_1LA1LD_1LE0RB_1RC0RA_0RE1RF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_10 : ~halts (TM_from_str "1RB0LG_1LC1LF_1LD0LB_0LE1LD_1RA---_0LA0RG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1RD0RB_0RE1RD_1LA---_0RA0LG_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14416_11 : ~halts (TM_from_str "1RB0LG_1LC1LF_1LD1LC_0RE0RA_1RF0LE_1RA---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1RD1RC_0LE0LA_1LF0RE_1LA---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_12 : ~halts (TM_from_str "1RB0LG_1LC1LF_1LD1RD_0RF1LE_---0RC_1LG0LA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1RD1LD_0LF1RE_---0LC_1RG0RA_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_13 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RA0LD_1LE0RA_1LA1LC_0LD1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1LA0RD_1RE0LA_1RA1RC_0RD1LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14416_14 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RB1RD_0LB1RE_0RF0LA_1LD0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1LB1LD_0RB1LE_0LF0RA_1RD0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7_13541.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13541) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_13541_00 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RF0LD_1LE0RC_0RE1LB_0LD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_1LF0RD_1RE0LC_0LE1RB_0RD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=11 d1=10 d1a=- *)
Lemma sbc7_13541_01 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LE1LD_0RE1LC_1LF0RF_1RE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_0RE1RD_0LE1RC_1RF0LF_1LE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [1] [1] [1] [1;1] [1;0] [1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13541_02 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LE1RD_0LA0RB_1LG0LF_1RA1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_0RE1LD_0RA0LB_1RG0RF_1LA1RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=11 d1=10 d1a=- *)
Lemma sbc7_13541_03 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RA1LD_0LE1LC_1LF0RG_1RE---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1LA1RD_0RE1RC_1RF0LG_1LE---_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [1] [1] [1] [1;1] [1;0] [1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13541_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1RE0LG_0RF---_0RB0RD_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1LE0RG_0LF---_0LB0LD_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13541_05 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LE1RD_1LD0RB_1LA1LF_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RE1LD_1RD0LB_1RA1RF_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13541_06 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LA_1RE0LF_1RG0LD_0LG---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0LD1RA_1LE0RF_1LG0RD_0RG---_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_13541_07 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RE1LD_1LE1LA_1LF0RG_0LG---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0LE1RD_1RE1RA_1RF0LG_0RG---_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13541_08 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LE0RB_---1LF_1LG0LA_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RE0LB_---1RF_1RG0RA_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13541_09 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LG0RB_---1LF_0LG0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RG0LB_---1RF_0RG0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13541_10 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LG0RB_---1LF_0LG0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RG0LB_---1RF_0RG0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13541_11 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0RB1LA_1RC0LF_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0LB1RA_1LC0RF_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13541_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0RB1LA_1RC0LF_0LA0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0LB1RA_1LC0RF_0RA0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13541_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0RB1LA_1RC0LF_0LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0LB1RA_1LC0RF_0RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13541_14 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LE0LD_0RB0RE_1RF1LA_0RG---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RE0RD_0LB0LE_1LF1RA_0LG---_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

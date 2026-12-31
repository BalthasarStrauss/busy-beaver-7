(* SBC7_17552.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17552) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17552_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LA1RD_0RE0RA_1RF---_1LA0LC_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_0RA1LD_0LE0LA_1LF---_1RA0RC_1RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17552_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_0RF---_1LB0LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_0LF---_1RB0RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17552_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_1RF---_1LC0RD_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_1LF---_1RC0LD_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17552_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LE_0RF---_1LB1LA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RE_0LF---_1RB1RA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17552_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LE1RD_1RC---_1RA0LF_1LG1LA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RE1LD_1LC---_1LA0RF_1RG1RA_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_17552_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LC0LD_0RE---_1LA1LE_0RC0RA_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RC0RD_0LE---_1RA1RE_0LC0LA_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17552_06 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LE1LD_1LB1RE_0RD1LF_0LA0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LA_1RE1RD_1RB1LE_0LD1RF_0RA0LD_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17552_07 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LF1LD_1LE1LG_1LC1RA_0RB0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RF1RD_1RE1RG_1RC1LA_0LB0RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17552_08 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RA_1LD1LE_0LF0LB_0LG0LD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LA_1RD1RE_0RF0RB_0RG0RD_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17552_09 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD1RE_1RE---_1RB1LF_1LB0LA_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RB_1RD1LE_1LE---_1LB1RF_1RB0RA_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E B F [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17552_10 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LF_1LB0RC_1LF0LB_0LA1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RF_1RB0LC_1RF0RB_0RA1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17552_11 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1LA_1LE0LE_0RF0LC_0LB1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1RA_1RE0RE_0LF0RC_0RB1LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17552_12 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD0LG_0LE0LB_0LF0LC_0RA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD0RG_0RE0RB_0RF0RC_0LA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17552_13 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RA_0LE0LD_0LA0LF_1LB1LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LA_0RE0RD_0RA0RF_1RB1RC_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17552_14 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD0RC_1LE---_1LA0LC_1RA0LE_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD0LC_1RE---_1RA0RC_1LA0RE_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

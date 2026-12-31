(* SBC7_17774.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17774) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17774_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LE_1LA1LD_0RG0RF_1RB0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RE_1RA1RD_0LG0LF_1LB0RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17774_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_---0RF_1RB0LA_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_---0LF_1LB0RA_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17774_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RD_1LA0LE_0LG1LB_---0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LD_1RA0RE_0RG1RB_---0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [1;1;1;0] [1;1;1;1] [0;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17774_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RF_1LB1LE_1LB0LE_1RB---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD0LF_1RB1RE_1RB0RE_1LB---_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17774_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LG_1LA1LE_0RG0LF_1LG---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD1RG_1RA1RE_0LG0RF_1RG---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17774_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LG_1LA1LE_1RB0LF_0LC---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD1RG_1RA1RE_1LB0RF_0RC---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17774_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LG_1LA1LE_1RB0LF_1LG---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD1RG_1RA1RE_1LB0RF_1RG---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_17774_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RG_1LA1LE_1RB0LF_1LC---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LG_1RA1RE_1LB0RF_1RC---_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17774_08 : ~halts (TM_from_str "1RB0LC_1RC1RC_1LD0RF_1LE0LD_1LA0LG_1RB1LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LC_1RD0LF_1RE0RD_1RA0RG_1LB1RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_17774_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0LE1LC_1LA0LG_1RA0RD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_0RE1RC_1RA0RG_1LA0LD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_17774_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0LE1LC_1LA1LD_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_0RE1RC_1RA1RD_1LA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17774_11 : ~halts (TM_from_str "1RB0LD_0LB0RC_0RD---_1LC1RE_1LF1LG_1LA0LG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_0LD---_1RC1LE_1RF1RG_1RA0RG_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17774_12 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD---_0LE0RA_1LG1LF_1LG0LF_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_1LD---_0RE0LA_1RG1RF_1RG0RF_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_17774_13 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD0LA_0LE0RA_1LC1LF_---0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_1LD0RA_0RE0LA_1RC1RF_---0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17774_14 : ~halts (TM_from_str "1RB0LD_0LC0LC_0LF0RD_1RE1LB_1LC0RA_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RC_0RF0LD_1LE1RB_1RC0LA_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

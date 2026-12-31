(* SBC7_19999.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19999) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19999_00 : ~halts (TM_from_str "1RB1RA_0LC1RG_1RF1LD_0RE1LG_---1LB_1LA1RA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19999_01 : ~halts (TM_from_str "1RB1RA_0LC1RG_1RF1LD_0RE1LG_---1LB_1LF1RA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19999_02 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RG_1LD1LE_0LF0LB_0LA0LD_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LG_1RD1RE_0RF0RB_0RA0RD_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19999_03 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RG_1LD1LE_0LF0LB_0LA0LD_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LG_1RD1RE_0RF0RB_0RA0RD_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19999_04 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1LF_0LE0LD_1RB0LF_1RF1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1RF_0RE0RD_1LB0RF_1LF1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19999_05 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RA_0LE0LD_1RB0LF_1LB0LG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LA_0RE0RD_1LB0RF_1RB0RG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19999_06 : ~halts (TM_from_str "1RB1RA_0RC0LA_0RD0LB_1LE1RB_1LD1LF_0LG0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_0LD0RB_1RE1LB_1RD1RF_0RG0RE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19999_07 : ~halts (TM_from_str "1RB1RA_0RC0LA_0RD0LB_1LE1RB_1LE1LF_0LG0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_0LD0RB_1RE1LB_1RE1RF_0RG0RE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19999_08 : ~halts (TM_from_str "1RB1RA_0RC0LA_0RD0RB_1LD1LE_0LF0LG_0LA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_0LD0LB_1RD1RE_0RF0RG_0RA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19999_09 : ~halts (TM_from_str "1RB1RA_0RC0LA_0RD0RB_1LD1LE_0LF0LG_0LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_0LD0LB_1RD1RE_0RF0RG_0RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19999_10 : ~halts (TM_from_str "1RB1RA_0RC0LA_0RD0RB_1LD1LE_0LF0LG_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_0LD0LB_1RD1RE_0RF0RG_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_19999_11 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD0LE_1LC0RG_0LF---_1LD1LB_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1LD0RE_1RC0LG_0RF---_1RD1RB_1LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B A [1] [1] [0] [1] [0;0;0;0] [0;0;1;0] [0;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_19999_12 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD0RG_1RE1LG_1LF---_0LG1RF_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_19999_13 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD0RG_1RE1LG_1RF---_0LG1LC_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19999_14 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0RF_0LE1RB_0RA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0LF_0RE1LB_0LA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7_14858.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14858) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14858_00 : ~halts (TM_from_str "1RB0RE_0RC0LG_1RD0LA_1LD0LE_1LF0RA_0LB1LC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14858_01 : ~halts (TM_from_str "1RB0RE_0RC0LG_1RD0LA_1LD0LE_1LF0RA_0LB1LC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14858_02 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0LF_0RE0RF_1RF---_1LG1RB_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14858_03 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0LG_1LA0LB_0LD1LF_1LC---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD0RG_1RA0RB_0RD1RF_1RC---_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14858_04 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0LG_1LA0LB_0LD1LF_1RE1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD0RG_1RA0RB_0RD1RF_1LE1RC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14858_05 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1LC_1RE0LE_0RF0RG_1LB1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14858_06 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD0LE_1RE0LF_0LF0LB_1RC1LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [1] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14858_07 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD0LF_0LE1LD_1RF1RB_1RG---_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14858_08 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD---_1LE0RB_1RG1LF_0RF0LC_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=110011 d1a=- *)
Lemma sbc7_14858_09 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RG_0LE---_0RG0LF_1RA1LE_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [1;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14858_10 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1LA_1LA1LE_0LG0LF_0LC0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1RA_1RA1RE_0RG0RF_0RC0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=001001 d1a=01 *)
Lemma sbc7_14858_11 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RA_0LE1LC_0LF0LD_1LB1LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LA_0RE1RC_0RF0RD_1RB1RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [0] [0;1;1] [0] [0;0;1;0;0;0] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=100110 d1a=- *)
Lemma sbc7_14858_12 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RA_1RE0LA_0LC1LF_1LA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LA_1LE0RA_0RC1RF_1RA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A D [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_14858_13 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RB_0LE0LD_1RG0LF_1LD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LB_0RE0RD_1LG0RF_1RD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_14858_14 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7_19091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_19091_00 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD1RE_0LE---_1RB0LF_1LG0LB_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19091_01 : ~halts (TM_from_str "1RB0RF_0RC0RE_0LD0LD_1LE1RB_1RA1LC_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19091_02 : ~halts (TM_from_str "1RB0RF_0RC0RE_0LD1LA_1LE1LD_1RA1LC_0RG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LE_0RD1RA_1RE1RD_1LA1RC_0LG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19091_03 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LC_0LE0LG_0RF0LE_1RA---_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19091_04 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LE_0RC0RB_1LF0LG_1RA0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19091_05 : ~halts (TM_from_str "1RB0RF_0RC0RF_0LD0LG_1LE0LB_1RA1LC_1RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LF_0RD0RG_1RE0RB_1LA1RC_1LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19091_06 : ~halts (TM_from_str "1RB0RF_0RC0RF_0LD0LG_1LE0LB_1RA1LC_1RB1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LF_0RD0RG_1RE0RB_1LA1RC_1LB1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19091_07 : ~halts (TM_from_str "1RB0RF_0RC0RF_0LD0LG_1LE0LB_1RF1LC_1RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LF_0RD0RG_1RE0RB_1LF1RC_1LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19091_08 : ~halts (TM_from_str "1RB0RF_0RC0RF_1LD1RE_0LE1LG_1RB0LB_0LC0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19091_09 : ~halts (TM_from_str "1RB0RF_0RC0RF_1RD0LE_1LC1RF_1LC1RD_1RB1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19091_10 : ~halts (TM_from_str "1RB0RF_0RC0RF_1RD1RE_0LE0RG_1LC1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_19091_11 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0LB_1LE0RB_1RA0LC_---1LA_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;1;0] [1] [1;0;1;0;1;1] [1;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_19091_12 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0LB_1RE0LC_---1LF_0LG1RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD0RB_1LE0RC_---1RF_0RG1LA_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19091_13 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RE_0LE---_1RF0LB_0RC1LG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19091_14 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RE_0LE0RA_1RB0LF_0RC0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

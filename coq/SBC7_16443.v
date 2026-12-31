(* SBC7_16443.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16443) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16443_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LG0RB_1LA0LC_0LG0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_0RG0LB_1RA0RC_0RG0RE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16443_01 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LG0RB_1LA0LC_1LG0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_0RG0LB_1RA0RC_1RG0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16443_02 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_1LG0RB_1LA0LC_1LG0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_1RG0LB_1RA0RC_1RG0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16443_03 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LG0RD_---1RE_0RF1RB_0LG0LC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RG0LD_---1LE_0LF1LB_0RG0RC_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16443_04 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RD0LB_0LA1RE_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16443_05 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RD0LB_0LA1RE_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16443_06 : ~halts (TM_from_str "1RB1LF_1LC1RC_0LD0RC_1RE1LA_0RB---_1LG0LC_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LC_0RD0LC_1LE1RA_0LB---_1RG0RC_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_16443_07 : ~halts (TM_from_str "1RB1LF_1LC1RC_0RG0LD_1RD1RE_0LA1RB_---1LG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E B [1] [0] [1;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16443_08 : ~halts (TM_from_str "1RB1LF_1LC1RC_0RG0LD_1RE0LE_1RA1RB_---0LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16443_09 : ~halts (TM_from_str "1RB1LF_1LC1RC_0RG0LD_1RE1LC_1RA0LF_---0LC_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16443_10 : ~halts (TM_from_str "1RB1LF_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA0RG_0LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16443_11 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD0LD_1RE0LA_0RB0RF_0LD1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16443_12 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD0LD_1RE0LA_0RB0RG_0LD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16443_13 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD0LD_1RE0LA_0RB0RG_0RD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16443_14 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA0LD_0LE0LG_1LA0RC_1RB---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_0LA0RD_0RE0RG_1RA0LC_1LB---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7_15046.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15046) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15046_00 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LE0LD_0LC0LG_1RA0LA_1RA1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RE0RD_0RC0RG_1LA0RA_1LA1RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15046_01 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RF0LD_1LA0RB_---0LB_1LE1RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15046_02 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RF0LD_1LA0RG_---0LB_1LE1RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15046_03 : ~halts (TM_from_str "1RB0RF_1LC1LF_---0LD_1RE0LE_1RB0LA_0RA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_15046_04 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LE0LD_0RB---_0RA1LF_0LG0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0RE0RD_0LB---_0LA1RF_0RG0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15046_05 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RA0LD_1LE---_1RE0RB_0LG1LD_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0LA0RD_1RE---_1LE0LB_0RG1RD_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15046_06 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RD1LC_1RG1LE_1RF0LC_0LA1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15046_07 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RD1LC_1RG1LE_1RF0LC_1LB1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_15046_08 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RE0LD_1RE1RC_1LB0RA_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0LE0RD_1LE1LC_1RB0LA_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15046_09 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LG0LD_1LE---_1RF0LC_0LD0RA_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_1RG0RD_1RE---_1LF0RC_0RD0LA_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15046_10 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1LE1LB_1RF0LG_0LD0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_1LE0RD_1RE1RB_1LF0RG_0RD0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15046_11 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE0LD_1RE0LE_1RB0LA_0RA0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15046_12 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RG0LD_1LE---_1LF0LG_0LB0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_1LG0RD_1RE---_1RF0RG_0RB0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15046_13 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LD0LB_1LE0RF_0RA1LB_1RD1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0RD0RB_1RE0LF_0LA1RB_1LD1RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15046_14 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LE0RD_1RA0LC_1LD1LE_1RA0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0RE0LD_1LA0RC_1RD1RE_1LA0LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

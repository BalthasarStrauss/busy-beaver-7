(* SBC7_17820.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17820) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17820_00 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LD_1LA0LB_1LB0RF_1RD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RD_1RA0RB_1RB0LF_1LD1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17820_01 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA0LB_---1LF_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA0RB_---1RF_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17820_02 : ~halts (TM_from_str "1RB0LC_0LB1RC_1LD0RF_0RB0LE_1LC0LA_0RA1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1LC_1RD0LF_0LB0RE_1RC0RA_0LA1LG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17820_03 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LA1RB_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RA1LB_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17820_04 : ~halts (TM_from_str "1RB0LC_0LC1LC_---1LD_0LE0LA_1LF0RG_0RE1LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RC_---1RD_0RE0RA_1RF0LG_0LE1RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17820_05 : ~halts (TM_from_str "1RB0LC_0LC1LD_1LF1LD_0LE0RD_1RF1LG_0RG---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RD_1RF1RD_0RE0LD_1LF1RG_0LG---_1RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17820_06 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1LE_0RE0LG_1RF1LB_1LA0RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD1RE_0LE0RG_1LF1RB_1RA0LE_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_17820_07 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD0RA_1LE0RG_1LF0LE_0LA1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1LD0LA_1RE0LG_1RF0RE_0RA1LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17820_08 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD0RF_1LE---_0LA0LB_1RB1RG_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD0LF_1RE---_0RA0RB_1LB1LG_1LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17820_09 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1LE_0RE1LA_1RF1LB_1LA0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1RE_0LE1RA_1LF1RB_1RA0LE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17820_10 : ~halts (TM_from_str "1RB0LC_0RC0RC_0LD1RF_0RE0LG_1LB1LE_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_0RD1LF_0LE0RG_1RB1RE_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17820_11 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LF_0RE1LA_1LE1LA_0LG0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RF_0LE1RA_1RE1RA_0RG0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17820_12 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1RE_0RC---_1LF1LG_1LA0LG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1LE_0LC---_1RF1RG_1RA0RG_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17820_13 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RF_1LE---_0LA0LB_1RB1RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LF_1RE---_0RA0RB_1LB1LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17820_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_0RB1LE_1RF0RA_1RG0RE_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_0LB1RE_1LF0LA_1LG0LE_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.

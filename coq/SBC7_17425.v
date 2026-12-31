(* SBC7_17425.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17425) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17425_00 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1LF_1LE---_1RB1LF_0LA0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1RF_1RE---_1LB1RF_0RA0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_17425_01 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1LD_1RA0LF_1LF0RD_1LC0LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD1RD_1LA0RF_1RF0LD_1RC0RE_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17425_02 : ~halts (TM_from_str "1RB0RE_1LB1RC_1LD1LC_1RA0LF_0RD0LE_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1LC_1RD1RC_1LA0RF_0LD0RE_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17425_03 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LF_0RD0LE_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RF_0LD0RE_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_17425_04 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1LA0LD_1RC1LF_1LB---_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LG0RD_1RA0RD_1LC1RF_1RB---_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=1001 *)
Lemma sbc7_17425_05 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1LA1LA_1RC1LF_1LB1RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LG0RD_1RA1RA_1LC1RF_1RB1LD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17425_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17425_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_0LE1LG_0LB1RB_1RA0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_0RE1RG_0RB1LB_1LA0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17425_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RF0LD_1LE---_0RF0LG_1LB1LA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LF0RD_1RE---_0LF0RG_1RB1RA_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17425_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0LC_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0RC_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17425_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1LE0LF_1RD1LA_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1RE0RF_1LD1RA_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17425_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1LE0LF_1RD1LA_0LG0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1RE0RF_1LD1RA_0RG0RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17425_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG1LD_1RE---_0RF1LF_0LC1LG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG1RD_1LE---_0LF1RF_0RC1RG_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_17425_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD1LC_1RA0LG_---1RF_1RA0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD1RC_1LA0RG_---1LF_1LA0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17425_14 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LG0LD_0LE---_1LF1RB_1LA0LC_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RG0RD_0RE---_1RF1LB_1RA0RC_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

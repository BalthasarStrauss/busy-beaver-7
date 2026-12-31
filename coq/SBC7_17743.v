(* SBC7_17743.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17743) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17743_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LE_1RF---_1LC0RD_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RE_1LF---_1RC0LD_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17743_01 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA0RD_1LA---_1RF0RA_1LA0LC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA0LD_1RA---_1LF0LA_1RA0RC_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17743_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LD0RC_1LE---_1LA0RC_1LG0RE_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0RD0LC_1RE---_1RA0LC_1RG0LE_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17743_03 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RG1LD_0LE---_1LA0RA_1RE0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LG1RD_0RE---_1RA0LA_1LE0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17743_04 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RF0LD_0LE---_1LA0RC_1RG0LB_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LD_0LF0RD_0RE---_1RA0LC_1LG0RB_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17743_05 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD1LD_1LE0LE_1RF0RB_1LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LD1RD_1RE0RE_1LF0LB_1RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17743_06 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_1LA1LG_0RA1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_1RA1RG_0LA1RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17743_07 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RA_1LC0RE_1LE0LF_0LA1RD_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LA_1RC0LE_1RE0RF_0RA1LD_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17743_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RA_0RE0RC_1LF1RD_0LA0LF_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LA_0LE0LC_1RF1LD_0RA0RF_1RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17743_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE0RC_1LF1RD_0LA0LF_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE0LC_1RF1LD_0RA0RF_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17743_10 : ~halts (TM_from_str "1RB0LG_0RC0LB_0LD1RD_1LE0RA_1RF1LF_1LB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RB_0RD1LD_1RE0LA_1LF1RF_1RB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17743_11 : ~halts (TM_from_str "1RB0LG_0RC0LB_0LD1RD_1LE0RA_1RF1LF_1LB0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RB_0RD1LD_1RE0LA_1LF1RF_1RB0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17743_12 : ~halts (TM_from_str "1RB0LG_0RC0LC_0RD0RA_1LD1LE_0LF---_0LG0LD_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RC_0LD0LA_1RD1RE_0RF---_0RG0RD_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17743_13 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0LA_0RE0LA_1LE0LF_1LB0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0RA_0LE0RA_1RE0RF_1RB0RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17743_14 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD1LC_0RE0LA_1LE0LF_1LB0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD1RC_0LE0RA_1RE0RF_1RB0RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

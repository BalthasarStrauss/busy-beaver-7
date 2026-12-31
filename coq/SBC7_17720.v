(* SBC7_17720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17720_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LB1LF_0RA1LD_0LE0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RB1RF_0LA1RD_0RE0RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17720_01 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0RF_0LE1RB_0RA1LF_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD0LF_0RE1LB_0LA1RF_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_02 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0LE0RF_1RA1LF_0LA1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0RE0LF_1LA1RF_0RA1RE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_03 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0LE1RB_1RA1LF_0LA1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0RE1LB_1LA1RF_0RA1RE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17720_04 : ~halts (TM_from_str "1RB0LD_1LB0RC_0LA1LD_0LE0RA_1LF0RF_1RD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_0RA1RD_0RE0LA_1RF0LF_1LD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17720_05 : ~halts (TM_from_str "1RB0LD_1LC---_1RG1RA_1RB0LE_1LF1LC_1LC1LA_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LG1LA_1LB0RE_1RF1RC_1RC1RA_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_06 : ~halts (TM_from_str "1RB0LD_1LC0LC_0LA0RD_0RF1RE_1LA0LG_0LG---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_0RA0LD_0LF1LE_1RA0RG_0RG---_1RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_07 : ~halts (TM_from_str "1RB0LD_1LC0LC_0LA0RD_1LB1RE_1LA0RF_1RE0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_0RA0LD_1RB1LE_1RA0LF_1LE0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_08 : ~halts (TM_from_str "1RB0LD_1LC0LC_0LA0RD_1LB1RE_1LA1RF_1LC1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_0RA0LD_1RB1LE_1RA1LF_1RC1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_17720_09 : ~halts (TM_from_str "1RB0LD_1LC0LE_1LA1RC_---1LB_1LG0RF_1RE0LA_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_1RA1LC_---1RB_1RG0LF_1LE0RA_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_10 : ~halts (TM_from_str "1RB0LD_1LC0LF_0LG0RD_0RE1RE_1LA0RF_0LA1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RF_0RG0LD_0LE1LE_1RA0LF_0RA1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_11 : ~halts (TM_from_str "1RB0LD_1LC0LG_0LF0RD_1LB1RE_1LA1RB_1RB---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_0RF0LD_1RB1LE_1RA1LB_1LB---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_12 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LE0RA_0RE1LA_1RF---_1LD0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RE0LA_0LE1RA_1LF---_1RD0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_13 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LF0RD_1LB1RE_1LA0RG_0LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RF0LD_1RB1LE_1RA0LG_0RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17720_14 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LF0RD_1LB1RE_1LA1RB_0RG---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RF0LD_1RB1LE_1RA1LB_0LG---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

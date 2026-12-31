(* SBC7_15335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15335_00 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC1RG_1RE0RG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC1LG_1LE0LG_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_15335_01 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE0LG_1LC1LE_0RF1RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE0RG_1RC1RE_0LF1LD_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_15335_02 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE0RF_1LC1LE_0RG1RD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE0LF_1RC1RE_0LG1LD_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_15335_03 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE1LG_1LC1LE_0RG1RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE1RG_1RC1RE_0LG1LD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_15335_04 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE1LG_1LC1LE_1RA1RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE1RG_1RC1RE_1LA1LD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15335_05 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LE0RD_1RE1LA_0LD0LG_0RC---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RE0LD_1LE1RA_0RD0RG_0LC---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15335_06 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LG0RD_1RE1LA_0LD0LC_0RC---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RG0LD_1LE1RA_0RD0RC_0LC---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15335_07 : ~halts (TM_from_str "1RB1LB_0LC0RF_1RF0LD_0RE1RB_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15335_08 : ~halts (TM_from_str "1RB1LB_0LC0RG_0LF0RD_1RE---_1LE0RA_1LA0LC_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0RF0LD_1LE---_1RE0LA_1RA0RC_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15335_09 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LB_1RF0LA_0LB---_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RB_1LF0RA_0RB---_1LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15335_10 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LB_1RF0LA_0LB---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RB_1LF0RA_0RB---_1LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15335_11 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LF_0RF0LA_1RC---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RF_0LF0RA_1LC---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15335_12 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LG_1RF0LA_0LB---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RG_1LF0RA_0RB---_1LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15335_13 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LG0LD_0RE0RC_0RF0RG_1RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15335_14 : ~halts (TM_from_str "1RB1LB_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

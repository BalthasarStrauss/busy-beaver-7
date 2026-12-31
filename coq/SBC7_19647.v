(* SBC7_19647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_19647_00 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RF1LD_1LA---_0LB1RG_1RG0LB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LC_1LF1RD_1RA---_0RB1LG_1LG0RB_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [1] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19647_01 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1LA_1RE1RF_1LA0LA_0RE0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19647_02 : ~halts (TM_from_str "1RB1LE_0LC0RD_0LA1LA_0LE---_0RF0LA_0RG0LD_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_0RA1RA_0RE---_0LF0RA_0LG0RD_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19647_03 : ~halts (TM_from_str "1RB1LE_0LC0RD_0RE0RD_1RC1LA_0LF0LG_1LA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_0LE0LD_1LC1RA_0RF0RG_1RA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19647_04 : ~halts (TM_from_str "1RB1LE_0LC0RD_0RE0RD_1RC1LD_0LF0LG_1LA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_0LE0LD_1LC1RD_0RF0RG_1RA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19647_05 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE---_1LB1RF_0RG1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE---_1RB1LF_0LG1RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19647_06 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE0RB_1LF0RG_0LG---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE0LB_1RF0LG_0RG---_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E B [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19647_07 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE0RF_1LB0RF_1LG1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE0LF_1RB0LF_1RG1LB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19647_08 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE0RG_1LF0RG_0LG---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE0LG_1RF0LG_0RG---_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19647_09 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE1LD_1LB0RF_1LF1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE1RD_1RB0LF_1RF1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19647_10 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE1RB_1LF1RG_0RG---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE1LB_1RF1LG_0LG---_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19647_11 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE1RG_1LB0RF_1LF1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE1LG_1RB0LF_1RF1LB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19647_12 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE1RG_1LB1RF_0RB0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE1LG_1RB1LF_0LB0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_19647_13 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LC_1RE1RF_1LD1LB_---0RG_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RC_1LE1LF_1RD1RB_---0LG_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19647_14 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RD_1RC1LA_1LF0LG_0LC0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LD_1LC1RA_1RF0RG_0RC0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

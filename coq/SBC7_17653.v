(* SBC7_17653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17653_00 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RF_0LE0RA_1LB0LF_0RB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_1RD1LF_0RE0LA_1RB0RF_0LB0LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17653_01 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RG_1LB---_0LF0LA_0RA0LB_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LG_1RB---_0RF0RA_0LA0RB_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17653_02 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RG_1LB---_0LF0LA_0RG0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LG_1RB---_0RF0RA_0LG0RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17653_03 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LC0RA_1LE1LA_0LA0LG_1LD1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RC0LA_1RE1RA_0RA0RG_1RD1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17653_04 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0LE_0LE1RB_0RA1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0RE_0RE1LB_0LA1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17653_05 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE0RF_0RA1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE0LF_0LA1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17653_06 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RB_1LG1LF_0LA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LB_1RG1RF_0RA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17653_07 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0LE_0LE1RB_0RA1LF_0LA1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0RE_0RE1LB_0LA1RF_0RA1RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17653_08 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RB_0RG1LF_0LB0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LB_0LG1RF_0RB0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17653_09 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE0LB_1RG1LF_0LA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE0RB_1LG1RF_0RA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17653_10 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE1LF_1RA1LF_0LA1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE1RF_1LA1RF_0RA1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17653_11 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE1RD_1RG1LF_0LA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE1LD_1LG1RF_0RA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17653_12 : ~halts (TM_from_str "1RB0LD_0RC1RA_0RD0LA_1LE0LG_1LF0RB_1LA---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_0LD0RA_1RE0RG_1RF0LB_1RA---_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17653_13 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RA_1LE1LE_0LA0LF_1LC1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LA_1RE1RE_0RA0RF_1RC1RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17653_14 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_0LE---_0RA1LF_0LG0LA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_0RE---_0LA1RF_0RG0RA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

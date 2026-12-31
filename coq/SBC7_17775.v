(* SBC7_17775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17775_00 : ~halts (TM_from_str "1RB0LD_0LC0LC_1LF0RD_1RE1LG_0RC1RB_1LD1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RC_1RF0LD_1LE1RG_0LC1LB_1RD1LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17775_01 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_0RE1RE_1LB1LA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_0LE1LE_1RB1RA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_17775_02 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RF0LD_1LE0RG_1LB0LE_0RD---_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_1LF0RD_1RE0LG_1RB0RE_0LD---_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17775_03 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RD1LA_1LE0RF_1LC0LE_1RB0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LC_1LD1RA_1RE0LF_1RC0RE_1LB0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17775_04 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1RE0LB_1RF---_1LC1RG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1LE0RB_1LF---_1RC1LG_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17775_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LG1LD_1LE0RF_0RD---_1LB0RC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_0RG1RD_1RE0LF_0LD---_1RB0LC_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17775_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE0RA_0LA1LE_0LD1RG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE0LA_0RA1RE_0RD1LG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17775_07 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1LB_0RA1LF_0LA1LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1RB_0LA1RF_0RA1RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17775_08 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_1RA1LF_0LA1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_1LA1RF_0RA1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17775_09 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RG_1RA1LF_0LA1LB_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LG_1LA1RF_0RA1RB_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17775_10 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1RB_0RA1LF_0LA1LB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1LB_0LA1RF_0RA1RB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17775_11 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1RB_1RA1LF_0RG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1LB_1LA1RF_0LG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17775_12 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1LE1RG_1RB1LF_0LE0LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1RE1LG_1LB1RF_0RE0RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17775_13 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RA_1LE1RD_0LA1LF_0LG0LE_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1LD0LA_1RE1LD_0RA1RF_0RG0RE_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17775_14 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RG_0LE1RB_0RF1LC_1RA---_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LG_0RE1LB_0LF1RC_1LA---_1RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

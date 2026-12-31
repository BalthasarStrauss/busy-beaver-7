(* SBC7_13415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_13415_00 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LE0LD_1RE1LA_0LD0LD_0RG---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LF_1RE0RD_1LE1RA_0RD0RD_0LG---_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C A [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13415_01 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RA1LD_0LE0RB_1LB1LB_0RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13415_02 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RF1LD_1LE0RB_0LC0LG_0RD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LF_1LF1RD_1RE0LB_0RC0RG_0LD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13415_03 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LD0RC_0LE0RB_1LF---_0LG1LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13415_04 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RA1LD_0LE0RB_1RF0LE_1LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13415_05 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RA1LD_0LE0RB_1RF0LG_1LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_13415_06 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RE0LD_1LB1LA_1RF---_0RD0RB_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13415_07 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0RC_1RE1LF_0RF0LA_1LG1LB_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_0RD0LC_1LE1RF_0LF0RA_1RG1RB_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_13415_08 : ~halts (TM_from_str "1RB0LC_0RC---_0RD0LA_1RE0LA_1RF1RB_1LD0LG_0LF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C D [0] [0] [0;1;0] [0] [1;1;0;0;1;0] [1;1;0;0;1;1] [0;1;0;0;1;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13415_09 : ~halts (TM_from_str "1RB0LC_0RC---_0RD0RG_1RE0LF_0LD1RG_1LD1RF_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13415_10 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1RG_1LE1RA_0LF0RB_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13415_11 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1RG_1LE1RA_1LF0LG_0RC0RF_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13415_12 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_0LE0LB_0RF1LC_0LA1RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_0RE0RB_0LF1RC_0RA1LG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13415_13 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_0LE0LB_0RF1LC_0LA1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_0RE0RB_0LF1RC_0RA1LG_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13415_14 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_0LE0LB_1RB1LC_0LE1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_0RE0RB_1LB1RC_0RE1LG_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7_15018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15018) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15018_00 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LF1RD_1RG0RE_0LC---_0LD0RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15018_01 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1LA_0LA1LE_1RA0LG_0RD1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1RA_0RA1RE_1LA0RG_0LD1RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15018_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_1RD1LB_---0RA_1RA0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_15018_03 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_1RF1LB_---0RA_0LG1RE_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LE1RA_1LF1RB_---0LA_0RG1LE_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15018_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RF0LD_1LE1RE_1LF0LG_0LB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LF0RD_1RE1LE_1RF0RG_0RB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_15018_05 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LE0LD_0RB1RA_1RF1LG_0RD---_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15018_06 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RD1LD_1LE1RA_1LB1LG_1RC0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LD1RD_1RE1LA_1RB1RG_1LC0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15018_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RE1LD_0RB1LG_0LF1RE_1RD0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_0LE1RD_0LB1RG_0RF1LE_1LD0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15018_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LD1LB_1RB0LG_---1RF_0RA0LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RD1RB_1LB0RG_---1LF_0LA0RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15018_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LD1LB_1RB0LG_---1RF_0RA1RB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RD1RB_1LB0RG_---1LF_0LA1LB_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15018_10 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LE1LD_0LB0LC_0RE1RA_0RG---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RE1RD_0RB0RC_0LE1LA_0LG---_0RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15018_11 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LE1LD_0LB0LC_0RE1RA_1RG---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RE1RD_0RB0RC_0LE1LA_1LG---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15018_12 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LG1LD_1RE0LC_---1RA_0LA0RD_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RG1RD_1LE0RC_---1LA_0RA0LD_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15018_13 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LG1LD_1RE0LC_0LD1RA_0RG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RG1RD_1LE0RC_0RD1LA_0LG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15018_14 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RB0LD_0LE1RA_1LB1LF_1RA0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1LB0RD_0RE1LA_1RB1RF_1LA0LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

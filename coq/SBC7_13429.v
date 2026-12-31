(* SBC7_13429.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13429) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13429_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA1LG_0LE1RB_1LB0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA1RG_0RE1LB_1RB0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13429_01 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA1LG_1LD1RB_1LB0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA1RG_1RD1LB_1RB0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13429_02 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1RC_1LA0RA_1LF1RF_1RG---_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13429_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1RF_0RB0RD_1LF1RA_0LG---_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13429_04 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1RF_0RB0RD_1LF1RA_0LG---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13429_05 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1RG_0LE0RA_0LG0RF_0RB---_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13429_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1RG_0RB0RD_1LF1RA_0LG---_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13429_07 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1RG_0RB0RF_1LF1RA_0LG0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13429_08 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0LB_1LE---_1LA1LD_1RD0RG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD0RB_1RE---_1RA1RD_1LD0LG_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13429_09 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0RA_1LE---_1LA1LD_0LC0RG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD0LA_1RE---_1RA1RD_0RC0LG_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13429_10 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0RA_1LE---_1LA1LD_0LC0RG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD0LA_1RE---_1RA1RD_0RC0LG_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13429_11 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0RA_1LE---_1RF0RE_0LF1LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD0LA_1RE---_1LF0LE_0RF1RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13429_12 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0RA_1RE0RG_0LE1LA_1RD---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD0LA_1LE0LG_0RE1RA_1LD---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13429_13 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0RA_1RE0RG_0LE1LA_1RD---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD0LA_1LE0LG_0RE1RA_1LD---_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13429_14 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0RA_1RE0RG_0LE1LA_1RD---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD0LA_1LE0LG_0RE1RA_1LD---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

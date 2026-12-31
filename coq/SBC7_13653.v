(* SBC7_13653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_13653_00 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RB_0LE0RA_1LF1RC_1LA0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LB_0RE0LA_1RF1LC_1RA0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_13653_01 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RB_0LE0RA_1LF1RC_1LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LB_0RE0LA_1RF1LC_1RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_13653_02 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RB_0LE0RA_1LG0RF_0LD---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LB_0RE0LA_1RG0LF_0RD---_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13653_03 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RD_1LE0RA_1LA1LF_0LG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LD_1RE0LA_1RA1RF_0RG---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;0] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13653_04 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RD_1LE0RA_1LA1LF_0LG---_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LD_1RE0LA_1RA1RF_0RG---_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;0] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_13653_05 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD---_1LE0RG_1LA1LF_1RF0LE_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1LD---_1RE0LG_1RA1RF_1LF0RE_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E A [0] [1] [1;0] [1] [0;1;0;1;0;1] [0;1;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_13653_06 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD---_1LE0RG_1LA1LF_1RF0LE_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1LD---_1RE0LG_1RA1RF_1LF0RE_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E A [0] [1] [1;0] [1] [0;1;0;1;0;1] [0;1;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13653_07 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD0LA_1LE0LG_1LA0LF_1LA---_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1LD0RA_1RE0RG_1RA0RF_1RA---_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_13653_08 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD0LE_1LE0RG_1LA0LF_1LC---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1LD0RE_1RE0LG_1RA0RF_1RC---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E A [0] [1] [1;0] [1] [0;1;0;1;0;1] [0;1;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_13653_09 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD0LE_1LE0RG_1LA0LF_1LC---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1LD0RE_1RE0LG_1RA0RF_1RC---_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E A [0] [1] [1;0] [1] [0;1;0;1;0;1] [0;1;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_13653_10 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD1LE_1LC1RG_1RF1LF_0LD0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13653_11 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD0RF_1LE---_0LA0RF_1RG0RB_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13653_12 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD1RG_1LA1RD_1LF---_1RC0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13653_13 : ~halts (TM_from_str "1RB0LD_0RC0RE_0RD0RB_0LE1RA_1LD0LF_0RG0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13653_14 : ~halts (TM_from_str "1RB0LD_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

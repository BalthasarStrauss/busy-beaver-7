(* SBC7_14073.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14073) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_14073_00 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LF_1RA1RA_1LF1LE_0LD0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1RF_1LA1LA_1RF1RE_0RD0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14073_01 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LG_0LG1LE_0LC0LF_0RA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1RG_0RG1RE_0RC0RF_0LA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_14073_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LG_0RA1LA_0LF0LC_1RE1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1RG_0LA1RA_0RF0RC_1LE1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14073_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0LC_1LB1LE_0LB0RF_0RC1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14073_04 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_0RE0LD_1LF1RA_0LG---_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14073_05 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD0RA_1LA1LD_1RC0RF_0RG1LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD0LA_1RA1RD_1LC0LF_0LG1RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14073_06 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD0RD_1LA0LD_1RF0LB_0RG---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD0LD_1RA0RD_1LF0RB_0LG---_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14073_07 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD1LG_1LA0LD_1LD1RF_0RC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD1RG_1RA0RD_1RD1LF_0LC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14073_08 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD1LG_1LA0RC_1LD1RF_0RC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD1RG_1RA0LC_1RD1LF_0LC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14073_09 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD1RF_1LE1LA_1RB0LD_1LD0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD1LF_1RE1RA_1LB0RD_1RD0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14073_10 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD1RF_1LE1LA_1RB0LD_1LD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD1LF_1RE1RA_1LB0RD_1RD0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14073_11 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD---_1LE1LG_0LF1RG_1RC1LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD---_1RE1RG_0RF1LG_1LC1RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14073_12 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD0LA_1LE1LG_0LF0LG_1RC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD0RA_1RE1RG_0RF0RG_1LC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14073_13 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD0LG_1LE---_1LF0LF_0RG1LA_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD0RG_1RE---_1RF0RF_0LG1RA_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14073_14 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD0RG_1LA1LF_1LC0RC_0LA---_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7_13581.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13581) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13581_00 : ~halts (TM_from_str "1RB0LC_1RC1LE_0RD---_1LE1RF_0LB1LC_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13581_01 : ~halts (TM_from_str "1RB0LC_1RC1LE_0RD---_1LE1RF_0LB1RF_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13581_02 : ~halts (TM_from_str "1RB0LC_1RC1LE_0RD1LA_0RE0LF_1LF1RC_0LG---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RE_0LD1RA_0LE0RF_1RF1LC_0RG---_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13581_03 : ~halts (TM_from_str "1RB0LC_1RC1LE_0RD1LA_0RE0RC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RE_0LD1RA_0LE0LC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13581_04 : ~halts (TM_from_str "1RB0LC_1RC1LE_0RD1LA_0RE1RC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RE_0LD1RA_0LE1LC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_13581_05 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LA1RD_0LB---_0RA1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13581_06 : ~halts (TM_from_str "1RB0LC_1RC1LF_0LD---_0LB1RE_0RF1LA_1LG0RD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0RD---_0RB1LE_0LF1RA_1RG0LD_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13581_07 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD---_1LE0RE_0LB1LC_0LG1LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD---_1RE0LE_0RB1RC_0RG1RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13581_08 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1LC_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13581_09 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD---_1LE1RG_0LB0RC_0RA1RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13581_10 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0LE_1LE1LA_0LB1LG_1RD0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0RE_1RE1RA_0RB1RG_1LD0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13581_11 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0LG_1LE0RE_0LB1LA_1RE0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0RG_1RE0LE_0RB1RA_1LE0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13581_12 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD1RE_1LE1RG_0LF0RB_0LA0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13581_13 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD1RF_1LE1RG_0LF0RB_0LA0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13581_14 : ~halts (TM_from_str "1RB0LC_1RC1LF_1RD0RG_0LE---_1LF1LE_0LA0RB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_1LD0LG_0RE---_1RF1RE_0RA0LB_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

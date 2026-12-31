(* SBC7_14619.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14619) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14619_00 : ~halts (TM_from_str "1RB0RC_0LC0RE_---1LD_1RC0LE_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_---1RD_1LC0RE_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14619_01 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LG1LD_0RB---_1RF1LB_1LC0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_0RG1RD_0LB---_1LF1RB_1RC0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14619_02 : ~halts (TM_from_str "1RB0RC_0LC0RE_1RB1LD_0LE---_1LF1RG_1LA0LF_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_1LB1RD_0RE---_1RF1LG_1RA0RF_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14619_03 : ~halts (TM_from_str "1RB0RC_0LC0RE_1RF1RD_0LB---_1LD1RF_1RF0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14619_04 : ~halts (TM_from_str "1RB0RC_0LC0RF_0LG0RD_1RE---_1LB0RA_1RB1LB_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LF_0RG0LD_1LE---_1RB0LA_1LB1RB_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14619_05 : ~halts (TM_from_str "1RB0RC_0LC0RF_0LG0RD_1RE---_1LB0RA_1RE1LB_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LF_0RG0LD_1LE---_1RB0LA_1LE1RB_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14619_06 : ~halts (TM_from_str "1RB0RC_0LC0RF_0LG0RD_1RE1LB_1LB0RA_---1LB_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LF_0RG0LD_1LE1RB_1RB0LA_---1RB_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14619_07 : ~halts (TM_from_str "1RB0RC_0LC0RF_0RA0RD_1LE---_0LF0LA_1RE0LG_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14619_08 : ~halts (TM_from_str "1RB0RC_0LC0RF_0RF1LD_0LE---_1LA0LA_1RG1RD_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14619_09 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LA0RD_0LE0RG_1LF1RC_1RD0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14619_10 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RD1LB_0RE0RD_1LG0RF_0LB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14619_11 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE0LD_1LC1LG_1RD0RF_1RG---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14619_12 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE1LD_0LB1LE_0RA0LF_1LG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LF_1LE1RD_0RB1RE_0LA0RF_1RG1LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14619_13 : ~halts (TM_from_str "1RB0RC_0LC0RG_---1LD_0LE0RA_1LF0RA_1LA0LF_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_---1RD_0RE0LA_1RF0LA_1RA0RF_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14619_14 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

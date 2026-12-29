(* SBC7_5208.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5208) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5208_00 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0LC_1RE0LB_1RA0RF_0RE---_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5208_01 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0LC_1RE0LB_1RA0RF_0RE---_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5208_02 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0LC_1RE0LB_1RA1RF_0RE---_0LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5208_03 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0LC_1RE0LB_1RA1RF_0RE---_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5208_04 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0LC_1RE0LB_1RA1RF_0RE---_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5208_05 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0LC_1RE0LB_1RA1RF_0RE---_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5208_06 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0LC_1RE0LB_1RA1RF_0RE---_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5208_07 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0LC_1RE0LB_1RA1RF_0RE---_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5208_08 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0RD_0LE0RB_1RF1LC_0RC---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1RD0LD_0RE0LB_1LF1RC_0LC---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5208_09 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD0RD_0LE1RF_1RF1LC_0RC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1RD0LD_0RE1LF_1LF1RC_0LC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5208_10 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LE1RD_1LE0RA_1LB1LF_0LE---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1RE1LD_1RE0LA_1RB1RF_0RE---_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5208_11 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LE1RD_1LE0RA_1LB1LF_0LE---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1RE1LD_1RE0LA_1RB1RF_0RE---_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5208_12 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LE1RD_1LE0RA_1LB1LF_0LE---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1RE1LD_1RE0LA_1RB1RF_0RE---_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5208_13 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LG1RD_0RE1RC_1LF1LB_1RD---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1RG1LD_0LE1LC_1RF1RB_1LD---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5208_14 : ~halts (TM_from_str "1RB0RC_1LA0LG_1RF1LD_1LE0RE_0LC1RF_0RD0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1LF1RD_1RE0LE_0RC1LF_0LD0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

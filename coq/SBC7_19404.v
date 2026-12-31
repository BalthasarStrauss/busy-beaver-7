(* SBC7_19404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19404_00 : ~halts (TM_from_str "1RB1LC_0LC0RF_---1RD_1LE0RA_1RG0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19404_01 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LD1LB_1RE1LD_1RB0RA_0RE1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19404_02 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LD1RD_0RE0LA_1LA0RG_1LC1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19404_03 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LD1RD_0RE0LA_1LA0RG_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19404_04 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LE0LD_0RE---_1LA0RB_0RG1LB_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_0RE0RD_0LE---_1RA0LB_0LG1RB_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19404_05 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LE0LD_1LE---_1LA0LG_1RG1LA_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_0RE0RD_1RE---_1RA0RG_1LG1RA_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19404_06 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LD1RD_1RE0LA_0RF1LB_1LC1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19404_07 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RD1RD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19404_08 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19404_09 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RE1RD_0RB0RE_1LC0LF_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19404_10 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RF1RD_1RE0LA_1LD0RF_1RA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19404_11 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RF1RD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19404_12 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RF1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19404_13 : ~halts (TM_from_str "1RB1LC_0LC0RG_1LE0RD_1LB1RF_1RA1LG_0RE0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LG_1RE0LD_1RB1LF_1LA1RG_0LE0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19404_14 : ~halts (TM_from_str "1RB1LC_0LC1LB_1LE1RD_0RE0RB_1LF0RC_0LA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RB_1RE1LD_0LE0LB_1RF0LC_0RA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

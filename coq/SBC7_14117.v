(* SBC7_14117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_14117_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_1RF0RE_1LB---_0RG0RD_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_1LF0LE_1RB---_0LG0LD_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14117_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD0LB_0RE0LE_0RF1LA_1LG1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RD0RB_0LE0RE_0LF1RA_1RG1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14117_02 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD1LA_1LE1LA_1LF---_0LG0RG_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RD1RA_1RE1RA_1RF---_0RG0LG_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14117_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD1RC_0RA0LE_0LC0LA_1RF1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14117_04 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD1RC_1RE0LB_0RG0RF_0LE---_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14117_05 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD1RC_1RG1LE_0RE1RA_---1LB_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14117_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1LA_0RE---_1RA0LG_1LB0RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RE1RA_0LE---_1LA0RG_1RB0LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14117_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1LA_0RE---_1RA0LG_1LB0RA_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RE1RA_0LE---_1LA0RG_1RB0LA_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14117_08 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1LA_0RE---_1RA0LG_1LG0RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RE1RA_0LE---_1LA0RG_1RG0LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14117_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LG1RD_0RE0RG_0LF1RA_0RC0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14117_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RB1RD_1RE---_1LA0RC_0RG1LF_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14117_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RD1LA_1RE---_1LF0RG_1RB0LA_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14117_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RG1RD_0RE---_0LF1RA_0RB0LC_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14117_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RG1RD_0RE---_0LF1RA_1RG0LC_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14117_14 : ~halts (TM_from_str "1RB0LF_0LC0RE_---0RD_1LA0LC_1RD0RA_1LG1LD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_---0LD_1RA0RC_1LD0LA_1RG1RD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

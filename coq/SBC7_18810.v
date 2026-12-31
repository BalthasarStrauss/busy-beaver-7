(* SBC7_18810.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18810) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18810_00 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD1RF_0LE0LG_1RF1LC_0RC0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD1LF_0RE0RG_1LF1RC_0LC0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18810_01 : ~halts (TM_from_str "1RB0RA_0RC1LG_1LD1RF_0LE0LB_1RB1LC_0RC0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RG_1RD1LF_0RE0RB_1LB1RC_0LC0RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18810_02 : ~halts (TM_from_str "1RB0RA_0RC1LG_1LD1RF_0LE0LB_1RF1LC_0RC0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RG_1RD1LF_0RE0RB_1LF1RC_0LC0RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_18810_03 : ~halts (TM_from_str "1RB0RA_0RC1RA_1RD0RG_1RE1LF_1RF---_0LG1LB_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18810_04 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD0RE_1LE1RF_1RA1LC_0RG---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18810_05 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD0RE_1LE1RF_1RA1LC_0RG---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18810_06 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD0LE_0RC0RG_1LF---_1RA1LC_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18810_07 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD0LF_0LE0RG_1LG0RB_1LC---_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18810_08 : ~halts (TM_from_str "1RB0RA_0RC1RE_0RD0LB_1LE---_1LA0LF_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18810_09 : ~halts (TM_from_str "1RB0RA_0RC1RE_0RD1LG_1LE---_1LA0LF_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18810_10 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD---_1LE1RE_1LA0LB_0RG0RA_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18810_11 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD0LG_1LE1RB_1RA1LC_0RE0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18810_12 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD0RG_1LE1RB_1RA1LC_0RE0LB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18810_13 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD0RG_1LE1RB_1RA1LC_0RE0RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18810_14 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD1LG_1LE1RB_1RA1LC_1LB0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

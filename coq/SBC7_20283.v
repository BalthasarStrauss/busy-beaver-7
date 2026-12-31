(* SBC7_20283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20283_00 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LE_0RA1LG_0RD0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RE_0LA1RG_0LD0RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20283_01 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LD_0LE0RC_1LA0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_---1RD_0RE0LC_1RA0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20283_02 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LD_0LE0RC_1LA0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_---1RD_0RE0LC_1RA0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20283_03 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LD_0LE0RG_1LA0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_---1RD_0RE0LG_1RA0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20283_04 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LD_1LE1LB_1RA0RC_0RG0RA_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20283_05 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LD_1LE1LB_1RA0RC_0RG0RA_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_20283_06 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LE1LD_0RE0LF_1LG1RA_0LC0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20283_07 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RD1LC_1RA1LE_---0LC_0RA0RG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_20283_08 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LA1LD_1LA1RA_1RD1RA_1LF0LG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20283_09 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LB_1RA0RC_1LD0LE_0RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20283_10 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LB_1RA0RC_1LD0LE_0RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20283_11 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB1LA_1RC0RG_1RG0LF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20283_12 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA1RD_1LB0LA_1RC0RB_0RG0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20283_13 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA1RD_1LB0RG_1RC0RB_0RG0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20283_14 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD1LB_1LE1LG_0RA0RB_1LC1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1RD1RB_1RE1RG_0LA0LB_1RC1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

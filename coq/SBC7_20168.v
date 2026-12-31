(* SBC7_20168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20168_00 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RB1RD_---1LE_1RG0LF_1LA0LF_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20168_01 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RD1LD_1LE1LF_1RB1LA_---0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_0LD1RD_1RE1RF_1LB1RA_---0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20168_02 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RG1LD_1LE1LF_1RB1LA_---0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_0LG1RD_1RE1RF_1LB1RA_---0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20168_03 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA0LB_1RA0RF_0LA0LB_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20168_04 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA1LD_0RD0LE_1LB0RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20168_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA1LD_0RD0LE_1LB0RF_0RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20168_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA1LD_0RD0LE_1LF0RG_1LC---_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20168_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD1LC_0LF0LE_0LC1LD_1LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LD1RC_0RF0RE_0RC1RD_1RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20168_08 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LA0LD_1LE0RE_0RF0LC_1LG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_20168_09 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_20168_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_20168_11 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_20168_12 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20168_13 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA0LD_0LE1RC_1RC0LC_0RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20168_14 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA0LD_1LE0RB_0LC0LF_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0LA0RD_1RE0LB_0RC0RF_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

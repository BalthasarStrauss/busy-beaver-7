(* SBC7_14753.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14753) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14753_00 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA1LD_0LC0LE_0RC0LF_1RA1LG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14753_01 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA1LD_0LC0LE_0RC0LF_1RG1LG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14753_02 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA1LD_0LC0LE_0RF0LF_1RA0LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14753_03 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA1LD_0LC0LE_0RF0LF_1RA1LG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14753_04 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RD1LD_0LE1LA_0LF0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_1LD1RD_0RE1RA_0RF0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14753_05 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA0LF_0RF1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA0RF_0LF1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14753_06 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA0LF_0RF1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA0RF_0LF1LG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14753_07 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA0LF_0RG---_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA0RF_0LG---_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14753_08 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA0LF_0RG---_0RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA0RF_0LG---_0LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14753_09 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA0LF_0RG---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA0RF_0LG---_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14753_10 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA1LF_0RF1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA1RF_0LF1LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14753_11 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA1LF_0RG---_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA1RF_0LG---_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14753_12 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA1LF_0RG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA1RF_0LG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14753_13 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA1LF_0RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA1RF_0LG---_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14753_14 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE1RA_0LA1LF_0RG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE1LA_0RA1RF_0LG---_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

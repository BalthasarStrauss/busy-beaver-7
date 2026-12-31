(* SBC7_19862.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19862) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19862_00 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_1LE1RB_0LA0LE_1RB0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_1RE1LB_0RA0RE_1LB0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19862_01 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_1LE1RB_0LA0LE_1RB1LG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_1RE1LB_0RA0RE_1LB1RG_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19862_02 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_1LE1RB_0LA0LE_1RD0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_1RE1LB_0RA0RE_1LD0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19862_03 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_1LE1RB_0LA0LE_1RD0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_1RE1LB_0RA0RE_1LD0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19862_04 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_1LE1RB_0LA0LE_1RD0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_1RE1LB_0RA0RE_1LD0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19862_05 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD0RE_0RC---_1LA0RG_1LG0LD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD0LE_0LC---_1RA0LG_1RG0RD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19862_06 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RA_0LE1RF_---1LF_0LA0RG_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19862_07 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RB_0LE0LD_1LA1LC_0LG0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RG0LF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19862_08 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RB_0LE0LD_1LA1LC_0LG1LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RG1RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19862_09 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RE_0LE1RA_1RB0LB_0LC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19862_10 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0LC_1LE---_1LG0LA_1RB0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD0RC_1RE---_1RG0RA_1LB0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19862_11 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD1LF_1LE0LG_0LA0LE_0LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD1RF_1RE0RG_0RA0RE_0RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19862_12 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD1LF_1LE1RB_0LA0LE_0LB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD1RF_1RE1LB_0RA0RE_0RB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19862_13 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD1RE_1LE1RB_0LA0LE_0LB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD1LE_1RE1LB_0RA0RE_0RB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19862_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD0RF_1RE0LC_1LE0LA_1LC1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_0RD0LF_1LE0RC_1RE0RA_1RC1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

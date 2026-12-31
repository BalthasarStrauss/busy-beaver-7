(* SBC7_19357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19357_00 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA1LC_1RF1RG_1LD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA1RC_1LF1LG_1RD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19357_01 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_1LA---_1RG1RF_1LC0RE_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA1RD_1RA---_1LG1LF_1RC0LE_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19357_02 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_1LA---_1RG1RF_1LC0RE_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA1RD_1RA---_1LG1LF_1RC0LE_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19357_03 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_1LA1LF_1RD1RF_1LG0RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA1RD_1RA1RF_1LD1LF_1RG0LE_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19357_04 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LD0LB_1LE0LF_0RF0RB_1RG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RD0RB_1RE0RF_0LF0LB_1LG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19357_05 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LE0RD_1RE1RG_0LA1RF_0LD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19357_06 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LF1RD_0LB---_1RF1RG_0LA1RG_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19357_07 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LG1LD_1RA1RG_1RD0RF_1LB---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19357_08 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LG1LD_1RA1RG_1RD1RF_1LG---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19357_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RD1LC_1RF0LB_0LF1RG_1LD1LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1LD1RC_1LF0RB_0RF1LG_1RD1RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19357_10 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1RD_0LA1RG_0RF0LF_1LD1RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19357_11 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_0LC1LF_1RG1RB_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_0RC1RF_1LG1LB_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19357_12 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC0RF_1RG1RE_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC0LF_1LG1LE_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_19357_13 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC0RF_1RG1RE_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC0LF_1LG1LE_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19357_14 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC0RF_1RG1RE_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC0LF_1LG1LE_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

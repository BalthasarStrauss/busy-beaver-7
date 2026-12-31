(* SBC7_17677.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17677) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17677_00 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RC_1LA1LG_0RA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LC_1RA1RG_0LA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17677_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LA_1RE0RA_1LF0RC_1LC1LD_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RA_1LE0LA_1RF0LC_1RC1RD_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_17677_02 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1LE_1LF0LA_1LC0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1RE_1RF0RA_1RC0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;1;0] [0] [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;1] [0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_17677_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE1LE_1LF0LA_1LC1LC_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE1RE_1RF0RA_1RC1RC_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;1;0] [0] [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;1] [0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17677_04 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_0LE0RA_1RB1LF_1LC1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_0RE0LA_1LB1RF_1RC1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17677_05 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD---_1LE0RE_0LF1LG_1LA1RB_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD---_1RE0LE_0RF1RG_1RA1LB_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17677_06 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0RF_0LE1RA_1LB1LC_1LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD0LF_0RE1LA_1RB1RC_1RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17677_07 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1RB_0LE1RA_1LB1LC_0LA0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1LB_0RE1LA_1RB1RC_0RA0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17677_08 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RF_1LE0LC_1LA0LF_1RB1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LF_1RE0RC_1RA0RF_1LB1RE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17677_09 : ~halts (TM_from_str "1RB0LG_0RC0RE_0LD0LA_0RE---_1RF0RA_1LA1LC_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_0RD0RA_0LE---_1LF0LA_1RA1RC_1RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17677_10 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1LA_1RB0LF_1LF0RD_1LC1LF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1RA_1LB0RF_1RF0LD_1RC1RF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17677_11 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD---_1LE1RB_0LF0LE_1RB1LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD---_1RE1LB_0RF0RE_1LB1RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17677_12 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD1LA_0RE1LC_1LD1RE_---0RE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD1RA_0LE1RC_1RD1LE_---0LE_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_17677_13 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE1RA_0LG1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE1LA_0RG1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_17677_14 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE1RG_1RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE1LG_1LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7_15732.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15732) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15732_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD1RG_1LE1LB_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD1LG_1RE1RB_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15732_01 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD1RG_1LE1LG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD1LG_1RE1RG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15732_02 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LB0RD_1LE1RB_0LF1LB_0LA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RB0LD_1RE1LB_0RF1RB_0RA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_03 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_0LE0LA_0LF---_1LA0RE_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_0RE0RA_0RF---_1RA0LE_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_04 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_0LE0LA_0LF---_1LA1LA_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_0RE0RA_0RF---_1RA1RA_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_05 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_0LE0LA_0LF---_1RE1LA_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_0RE0RA_0RF---_1LE1RA_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_06 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_1LE0LA_0LF---_1LA0RE_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_1RE0RA_0RF---_1RA0LE_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_07 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_1LE0LA_0LF---_1LA1LA_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_1RE0RA_0RF---_1RA1RA_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_08 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_1LE0LA_0LF---_1RE1LA_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_1RE0RA_0RF---_1LE1RA_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_09 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_1LE0LA_0LF1RB_1LA0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_1RE0RA_0RF1LB_1RA0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_10 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_1RE0LA_1LA0LF_0RE1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_1LE0RA_1RA0RF_0LE1RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_11 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_1RE0LA_1LA0LF_0RF1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_1LE0RA_1RA0RF_0LF1RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15732_12 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LD_1RB0LE_1LF1RC_1RF1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RD_1LB0RE_1RF1LC_1LF1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15732_13 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD---_0LE0LF_1LA1LF_1LA0RA_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD---_0RE0RF_1RA1RF_1RA0LA_1LG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15732_14 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD0RE_0RE1RC_1RF0LF_1LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

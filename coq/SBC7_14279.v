(* SBC7_14279.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14279) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14279_00 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RG_1LE0RB_0LD0LA_0LC1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14279_01 : ~halts (TM_from_str "1RB0LF_1RC0LE_0LD0RG_1LA1LB_1LF0RB_0LD1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_0RD0LG_1RA1RB_1RF0LB_0RD1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14279_02 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD0RB_1LE0RF_0LA0LC_0RG1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G C [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14279_03 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD0RG_1LE0RF_0LA0LC_0RE1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14279_04 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LB_1LE1RD_0LA0RC_1LG0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD1RB_1RE1LD_0RA0LC_1RG0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E B [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14279_05 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14279_06 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LE_0LB0RC_0LA0RE_0RC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1RE_0RB0LC_0RA0LE_0LC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14279_07 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LE_0LB0RC_0LA0RE_0RC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1RE_0RB0LC_0RA0LE_0LC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14279_08 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LE_0LE0LC_0LA0RE_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1RE_0RE0RC_0RA0LE_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14279_09 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LE_0LG0LC_0LA0RE_0LC0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1RE_0RG0RC_0RA0LE_0RC0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14279_10 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LE_0LG0LC_0LA0RE_0LC0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1RE_0RG0RC_0RA0LE_0RC0LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14279_11 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LE_0LG0LC_0LA0RE_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1RE_0RG0RC_0RA0LE_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14279_12 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LE_0LG0LC_0LA0RE_0LC1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1RE_0RG0RC_0RA0LE_0RC1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14279_13 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LE_1LG0LC_0LA0RE_0LC0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1RE_1RG0RC_0RA0LE_0RC0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14279_14 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LE_1LG0LC_0LA0RE_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1RE_1RG0RC_0RA0LE_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

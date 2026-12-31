(* SBC7_14019.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14019) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14019_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0RA_1LG0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0LA_1RG0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14019_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0RA_1LG0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0LA_1RG0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14019_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0RA_1LG0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0LA_1RG0RD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14019_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0RF1RE_1LF0RA_0LG0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0LF1LE_1RF0LA_0RG0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14019_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RC1LA_1LE0RB_0LF---_0RA1LG_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LC1RA_1RE0LB_0RF---_0LA1RG_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14019_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RC1LA_1LE0RB_0LF---_0RA1LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LC1RA_1RE0LB_0RF---_0LA1RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14019_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RF1LD_1LE1LC_0LC1RG_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LF1RD_1RE1RC_0RC1LG_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14019_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RG1LA_0LC1RE_1LF0RA_0LG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LG1RA_0RC1LE_1RF0LA_0RG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D E [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0110 d1a=- *)
Lemma sbc7_14019_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RA1RF_1LC0RA_1RG---_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_0LA1LF_1RC0LA_1LG---_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14019_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1LC1RF_1LC0RA_0LF1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1RC1LF_1RC0LA_0RF1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14019_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1LC1RF_1LC0RA_1RG0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1RC1LF_1RC0LA_1LG0LA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14019_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RA_0LF0RF_0RB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LA_0RF0LF_0LB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14019_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF0LG_1LA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF0RG_1RA1LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14019_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB1LF_0LF1LG_0RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB1RF_0RF1RG_0LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14019_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB1LF_0LF1LG_0RB0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB1RF_0RF1RG_0LB0RC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

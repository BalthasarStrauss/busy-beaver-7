(* SBC7_8383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8383_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LC1LE_0RB---_1RG1RB_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RC1RE_0LB---_1LG1LB_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8383_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LC1LE_0RB---_1RG1RB_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RC1RE_0LB---_1LG1LB_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_8383_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LC1LE_0RB---_1RG1RB_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RC1RE_0LB---_1LG1LB_1RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8383_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LG0LE_0RC---_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RG0RE_0LC---_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8383_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LG0LE_0RF---_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RG0RE_0LF---_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8383_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LG0LE_1LF---_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RG0RE_1RF---_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8383_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LG0LE_1LF---_0RG1RB_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RG0RE_1RF---_0LG1LB_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8383_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LG1LE_1RB---_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RG1RE_1LB---_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8383_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LG_0LE0RA_1LC0LE_1RB1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RG_0RE0LA_1RC0RE_1LB1RA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8383_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LG_0LE0RA_1LC0LE_1RB1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RG_0RE0LA_1RC0RE_1LB1RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8383_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LG_0LE0RA_1LF---_1LG0RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RG_0RE0LA_1RF---_1RG0LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_8383_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LG_1RB0LE_0LB1LC_1LE1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RG_1LB0RE_0RB1RC_1RE1LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8383_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LE0LA_0LF1LG_0RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RE0RA_0RF1RG_0LC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8383_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LE0LA_1LA0LF_0RG---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RE0RA_1RA0RF_0LG---_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8383_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LE0LA_1LA0LF_0RG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RE0RA_1RA0RF_0LG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

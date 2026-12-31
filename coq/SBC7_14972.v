(* SBC7_14972.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14972) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14972_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_---1LD_1RB1LD_1LF1LB_1RG0RG_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14972_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_0LD1LC_1RA0LA_0LB1LD_1RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1] [0] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14972_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RD1LC_---1LA_1LF1LB_1RG0RG_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14972_03 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RD1LD_1LA0RF_1LB1RC_0RE0LG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14972_04 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA---_1LD0RG_1LB0LF_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA---_1RD0LG_1RB0RF_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14972_05 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA---_1LD0RG_1LB0LF_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA---_1RD0LG_1RB0RF_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14972_06 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA---_1LD1RF_0RE0LG_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA---_1RD1LF_0LE0RG_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14972_07 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA---_1LD1RG_1LB0LF_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA---_1RD1LG_1RB0RF_0LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14972_08 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA---_1RF0LC_1LC1LG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA---_1LF0RC_1RC1RG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14972_09 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA---_1RF1RF_1LC1LG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA---_1LF1LF_1RC1RG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14972_10 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA1LF_1LD0RD_0RE0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA1RF_1RD0LD_0LE0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14972_11 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE0LD_1LA1LG_1LD0RD_1LB0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0LE0RD_1RA1RG_1RD0LD_1RB0RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14972_12 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA0RD_0RB0LC_1RC---_1LG1LF_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14972_13 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA0RD_0RB0LD_1RC---_1LG1LF_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14972_14 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA0RD_1LA0LG_1LC0RC_1LE0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA0LD_1RA0RG_1RC0LC_1RE0RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

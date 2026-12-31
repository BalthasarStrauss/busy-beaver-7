(* SBC7_19379.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19379) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_19379_00 : ~halts (TM_from_str "1RB1LB_1LC1LF_0RD1RC_0RE1LE_1RF---_0LA1RG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D C [1] [0] [1;0] [0] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19379_01 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LD0LB_1LE0RE_1RF1LE_1LA0RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RD0RB_1RE0LE_1LF1RE_1RA0LE_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19379_02 : ~halts (TM_from_str "1RB1LB_1LC1LG_0RA0LD_1LE---_1RE0LF_0LC1RC_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0LA0RD_1RE---_1LE0RF_0RC1LC_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19379_03 : ~halts (TM_from_str "1RB1LB_1LC1LG_1LD0LB_1RD0RE_1LA0RF_1RE1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1RD0RB_1LD0LE_1RA0LF_1LE1RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19379_04 : ~halts (TM_from_str "1RB1LB_1LC1LG_1LE0RD_---1RC_1LF1RE_0RD1RA_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1RE0LD_---1LC_1RF1LE_0LD1LA_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19379_05 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RE0RD_0RC1RC_1RF0LA_0LE---_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19379_06 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RE0RD_1LF0RB_0LF0RD_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LE0LD_1RF0LB_0RF0LD_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19379_07 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RF1LD_1RE0LB_---0RC_1LA1LE_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LF1RD_1LE0RB_---0LC_1RA1RE_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19379_08 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RF1LD_1RE0LB_---0RC_1LA1LE_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LF1RD_1LE0RB_---0LC_1RA1RE_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19379_09 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LE1RD_0LF0RB_0RG1LD_1LA1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_0RE1LD_0RF0LB_0LG1RD_1RA1RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19379_10 : ~halts (TM_from_str "1RB1LB_1LC1RC_0RA1LD_1LE0LC_1RF1RD_---0RG_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19379_11 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LD0RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19379_12 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LD1RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19379_13 : ~halts (TM_from_str "1RB1LB_1LC1RE_1RB1LD_0RA0LA_---0RF_1LG0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_1LB1RD_0LA0RA_---0LF_1RG0LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C D [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19379_14 : ~halts (TM_from_str "1RB1LB_1LC1RE_1RB1LD_0RA0LA_---0RF_1LG0RG_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_1LB1RD_0LA0RA_---0LF_1RG0LG_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C D [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

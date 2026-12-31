(* SBC7_14372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14372_00 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RF1LD_0LE0RD_1RC1LF_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LF1RD_0RE0LD_1LC1RF_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14372_01 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RF1LD_0LE0RG_1RC1LF_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LF1RD_0RE0LG_1LC1RF_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14372_02 : ~halts (TM_from_str "1RB0LG_1LB0RC_1LE0RD_1LA0LA_0LF1RD_0RD1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_1RE0LD_1RA0RA_0RF1LD_0LD1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_14372_03 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_0RE1RB_1RF1RF_0LA---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14372_04 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD0LF_0LE0LC_0RA0LG_0RE1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD0RF_0RE0RC_0LA0RG_0LE1RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14372_05 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD0LG_1LE0RE_1RF0LC_0LF0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD0RG_1RE0LE_1LF0RC_0RF0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14372_06 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD1LG_0LE0LC_1LF0RA_1RE---_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD1RG_0RE0RC_1RF0LA_1LE---_0LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14372_07 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD1RE_1LA---_1LF0RE_0RC0LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD1LE_1RA---_1RF0LE_0LC0RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14372_08 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD1RE_1LA1LF_0LD0RC_0RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD1LE_1RA1RF_0RD0LC_0LG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=1 *)
Lemma sbc7_14372_09 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD0LF_1LA0RE_1RD1RA_0LA0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD0RF_1RA0LE_1LD1LA_0RA0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14372_10 : ~halts (TM_from_str "1RB0LG_1LB1RC_1RE0RD_0LC1RB_0LF0RB_1LA1RF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_14372_11 : ~halts (TM_from_str "1RB0LG_1LB1RC_1RF0LD_1LC1LE_1RF1LG_1RA0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_1LF0RD_1RC1RE_1LF1RG_1LA0LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_14372_12 : ~halts (TM_from_str "1RB0LG_1LB1RC_1RF0LD_1LC1LE_1RF1LG_1RA0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_1LF0RD_1RC1RE_1LF1RG_1LA0LE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14372_13 : ~halts (TM_from_str "1RB0LG_1LC---_---0LD_1RE0LA_0RF0RG_0LA1RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14372_14 : ~halts (TM_from_str "1RB0LG_1LC---_---0LD_1RE1LF_0RF---_0LA0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_---0RD_1LE1RF_0LF---_0RA0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

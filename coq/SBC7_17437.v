(* SBC7_17437.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17437) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17437_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LC_0LF0LE_0LC1LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RC_0RF0RE_0RC1RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17437_01 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1RE_1RC0LF_0LE0RA_0LA1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1LE_1LC0RF_0RE0LA_0RA1RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17437_02 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD1LG_0LB0LC_0LF1RE_0RA0RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD1RG_0RB0RC_0RF1LE_0LA0LE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17437_03 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0LG_1LE1LB_1LB0RF_0RD1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD0RG_1RE1RB_1RB0LF_0LD1LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17437_04 : ~halts (TM_from_str "1RB1LC_1LA1RA_0LB1RD_1RE0RC_1LF1LD_---0LG_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LA_0RB1LD_1LE0LC_1RF1RD_---0RG_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17437_05 : ~halts (TM_from_str "1RB1LC_1LA1RA_1LD0RF_1LE1RD_1LB1LG_---1RC_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LA_1RD0LF_1RE1LD_1RB1RG_---1LC_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17437_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_1LE0RE_1RD0LF_1RA---_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RG_1RE0LE_1LD0RF_1LA---_1LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17437_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_1LE0RF_1RD---_1RD1LA_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RG_1RE0LF_1LD---_1LD1RA_1LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17437_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_0RF---_0LA0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_0LF---_0RA0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_17437_09 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_---0RE_1LA0RF_1RA0RG_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_---0LE_1RA0LF_1LA0LG_0LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17437_10 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LE0LD_1LA0LF_0LG1RF_0RB---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0RE0RD_1RA0RF_0RG1LF_0LB---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_17437_11 : ~halts (TM_from_str "1RB1LC_1LC0RA_1LF1LD_0LE0LC_0LB1RG_0RE0RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1RF1RD_0RE0RC_0RB1LG_0LE0LB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C B [1] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17437_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA---_0LC1LF_0LG0LE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA---_0RC1RF_0RG0RE_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17437_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA---_0LC1LG_1RB0LE_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA---_0RC1RG_1LB0RE_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17437_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

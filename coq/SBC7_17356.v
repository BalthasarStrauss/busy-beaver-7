(* SBC7_17356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17356_00 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_1RE1LB_0RF1RE_1LG1LB_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_1LE1RB_0LF1LE_1RG1RB_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17356_01 : ~halts (TM_from_str "1RB---_0LC0LG_1RB0RD_1RE1LF_1LF0RC_1LB0LE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LB0LD_1LE1RF_1RF0LC_1RB0RE_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17356_02 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_1LE1RD_1LC1RF_0LA0RD_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LD1RB_1RE1LD_1RC1LF_0RA0LD_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17356_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LC_1RE1LG_1LE1LB_0RD1LA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RC_1LE1RG_1RE1RB_0LD1RA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17356_04 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_1RE0LC_0RB0RA_1LD1LE_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RF0LD_1LE0RC_0LB0LA_1RD1RE_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17356_05 : ~halts (TM_from_str "1RB---_0RC0LD_0LD1RG_0LE0LD_0LA1LF_1LB0LA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0RD1LG_0RE0RD_0RA1RF_1RB0RA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17356_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RF_1RA1LC_0LC0LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LF_1LA1RC_0RC0RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17356_07 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RD_0RE0RC_1LF0LA_1LB0LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LD_0LE0LC_1RF0RA_1RB0RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17356_08 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RE_0LE1RB_0RA1LF_1LG0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1LE_0RE1LB_0LA1RF_1RG0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17356_09 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0LD_1LB1LC_0LA0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0RD_1RB1RC_0RA0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17356_10 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LA_0LE0LF_1LF1RC_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RA_0RE0RF_1RF1LC_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17356_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF1LC_1RB0LE_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF1RC_1LB0RE_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17356_12 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0RC_1LF0LA_0RG0LB_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0LC_1RF0RA_0LG0RB_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17356_13 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1RF_0LF0LC_1RB0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1LF_0RF0RC_1LB0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17356_14 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_0RE0RC_1LF0LA_1LB0LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_0LE0LC_1RF0RA_1RB0RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

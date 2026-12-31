(* SBC7_13148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_13148_00 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1LA_1LF0RE_1RF0RC_1LG1LC_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RF1RA_1RF0LE_1LF0LC_1RG1RC_0LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13148_01 : ~halts (TM_from_str "1RB---_1LC0RD_0RD0LC_1LE1RG_1LF0RC_1RB1RC_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13148_02 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0LD_1RE1LF_1RB0RA_0LG0LB_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13148_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LF_0LE1RA_1LD1RC_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13148_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0RC_1LE0LA_0LF1RG_0RC1LD_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RA0LC_1RE0RA_0RF1LG_0LC1RD_0RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13148_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0RC_1LE0LG_0LF1RD_1LB1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RA0LC_1RE0RG_0RF1LD_1RB1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13148_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_0RE1LG_0LC0RA_1RE1LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13148_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RB_0RE0LB_1RC1RD_1RE1LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13148_08 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1RE0RE_0LF0RB_1LA1LG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RG0RD_1LE0LE_0RF0LB_1RA1RG_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13148_09 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_1RG0RE_1RF0LB_0RB1LC_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_1LG0LE_1LF0RB_0LB1RC_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13148_10 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0RD_1LG1RE_0LF0RA_0LG1LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LE0LD_1RG1LE_0RF0LA_0RG1RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13148_11 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0LD_0RE1LB_1RC1RG_0RA0RE_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13148_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LA0LD_0RA0LF_1LF0RC_0LG1RC_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RA0RD_0LA0RF_1RF0LC_0RG1LC_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13148_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LF1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RF1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13148_14 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_1RB1LF_1RF1RB_0LC0LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RC_1LB1RF_1LF1LB_0RC0RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

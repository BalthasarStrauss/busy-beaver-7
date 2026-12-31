(* SBC7_17950.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17950) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17950_00 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RG_0RD1LE_0LF---_0RG1LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LG_0LD1RE_0RF---_0LG1RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17950_01 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD1RF_0LE0LF_1RB1LC_0RC0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD1LF_0RE0RF_1LB1RC_0LC0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17950_02 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD1RF_0LE0LF_1RB1LC_0RC0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD1LF_0RE0RF_1LB1RC_0LC0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17950_03 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD1RF_0LE0LF_1RF1LC_0RC0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD1LF_0RE0RF_1LF1RC_0LC0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17950_04 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RF_1LE0LG_0LA0RA_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LF_1RE0RG_0RA0LA_1LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17950_05 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RF_1LE0LG_0LA0RA_1RB0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1RD0LF_1RE0RG_0RA0LA_1LB0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17950_06 : ~halts (TM_from_str "1RB0LC_0RC1RC_0LD1RE_1LB1LF_0RF0LA_1LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LC_0RD1LE_1RB1RF_0LF0RA_1RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17950_07 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD1LG_1RE1LF_0RF0LA_1LC0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD1RG_1LE1RF_0LF0RA_1RC0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17950_08 : ~halts (TM_from_str "1RB0LC_1LA0LA_1RD1LE_0RE---_0LG0RF_0RB1RD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RA_1LD1RE_0LE---_0RG0LF_0LB1LD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17950_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_0RF1RB_1LG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_0LF1LB_1RG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17950_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_0LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_0RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17950_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_0LG0RA_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_0RG0LA_1RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17950_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_0LG0RA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_0RG0LA_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17950_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_1LG0RA_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_1RG0LA_1LG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17950_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_1RG0RA_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_1LG0LA_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

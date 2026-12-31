(* SBC7_20035.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20035) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_00 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_0LE0RF_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_0RE0LF_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_01 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_1RA0LE_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_1LA0RE_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_02 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_1RA0LE_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_1LA0RE_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_03 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_1RC0LE_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_1LC0RE_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_04 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_1RC0LE_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_1LC0RE_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20035_05 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0LD_1LE0RG_0RA0LF_1LC1LB_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20035_06 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0LD_1LE0RG_0RA0LF_1LC1LB_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_07 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0RA_1LE0LA_0RD0LF_1LG1LD_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1LD0LA_1RE0RA_0LD0RF_1RG1RD_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20035_08 : ~halts (TM_from_str "1RB1RB_0RC0LB_1RD1RF_1LE0LG_1RA0LD_1LG---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20035_09 : ~halts (TM_from_str "1RB1RB_0RC0LD_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20035_10 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0LF_0LE0RE_1RF1LC_0RA1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0RF_0RE0LE_1LF1RC_0LA1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_11 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RF_0LE0RG_0RA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LF_0RE0LG_0LA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_12 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RF_0LE1RB_0RA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LF_0RE1LB_0LA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_13 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RF_0LE1RG_0RA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LF_0RE1LG_0LA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20035_14 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RG_0LE---_1RG1LF_0LB1LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LG_0RE---_1LG1RF_0RB1RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

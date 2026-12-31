(* SBC7_14129.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14129) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RE1LD_1LB1RE_0RD1LA_0RE---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_1LE1RD_1RB1LE_0LD1RA_0LE---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14129_01 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RE1LD_1LE0RG_0RA1LF_0LC---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_1LE1RD_1RE0LG_0LA1RF_0RC---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_02 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RG0LD_1LE1RF_0LF1RA_0RB1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_03 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RG0RD_1LE1RF_0LF1RA_0RB1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RG1RD_0LE0RA_0RB1RF_1LD1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_05 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_0RE1LB_1LA1LG_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_0LE1RB_1RA1RG_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_06 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_0RE1LB_1LA1LG_1LG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_0LE1RB_1RA1RG_1RG---_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_07 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_0RE1LB_1LA1LG_1LG---_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_0LE1RB_1RA1RG_1RG---_1LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_08 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_1RE0LC_1LA1RB_1LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_1LE0RC_1RA1LB_1RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14129_09 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_1RE0LC_1LA1RB_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_1LE0RC_1RA1LB_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_10 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_1RE0LC_1LA1RB_1LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_1LE0RC_1RA1LB_1RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14129_11 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_1RE0LC_1LE1RB_1LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_1LE0RC_1RE1LB_1RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14129_12 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_1RE0LC_1LE1RB_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_1LE0RC_1RE1LB_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14129_13 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_1RE0LC_1LE1RB_1LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_1LE0RC_1RE1LB_1RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14129_14 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_1RE0LC_1LF1RB_1LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_1LE0RC_1RF1LB_1RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
